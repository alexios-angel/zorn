//! When to restart, change the mode, clean up and simplify.
//!
//! Everything is counted in conflicts or in ticks (steps of work) and never in
//! seconds, so that a run can be repeated. The numbers are CaDiCaL's.

use crate::average::Average;

const RESTART_INTERVAL: u64 = 2;
const REPHASE_INTERVAL: u64 = 1000;
/// How many conflicts the first focused phase takes. Its work then sets the
/// length of all later phases.
const FIRST_PHASE: u64 = 1000;
/// Tests ask small questions, so they meet it early.
const ELIMINATION_INTERVAL: u64 = if cfg!(debug_assertions) { 1 } else { 2000 };
const FIRST_REDUCTION: u64 = 300;
const REDUCTION_INTERVAL: f64 = 25.0;
/// Restart when recent clauses are this much worse than the average.
const RESTART_MARGIN: f64 = 1.1;

/// Glues from this number on are counted together.
const MAX_COUNTED_GLUE: usize = 63;
/// With fewer uses than this, the usual tiers are better than measured ones.
const MIN_COUNTED_USES: u64 = 5000;

/// The limits on how much work is done before something happens.
#[derive(Clone)]
pub(crate) struct Schedule {
    fast_glue: [Average; 2],
    slow_glue: [Average; 2],
    pub(crate) decision_rate: [Average; 2],
    pub(crate) reason_side: [Delay; 2],
    /// The work done in focused and in stable mode.
    pub(crate) ticks: [u64; 2],

    pub(crate) restart: u64,
    pub(crate) reluctant: Reluctant,
    pub(crate) reduce: u64,
    pub(crate) tiers: [Tiers; 2],

    pub(crate) eliminate: u64,
    pub(crate) elimination_interval: u64,
    eliminations: u64,

    pub(crate) rephase: u64,
    /// How often the values were reset in each mode, for this question.
    pub(crate) rephased: [u64; 2],

    /// Whether the search always stays in stable mode, or always in the other one.
    pub(crate) only_stable: Option<bool>,
    phase_start: u64,
    /// The ticks of the first focused phase, once it is over.
    first_phase: Option<u64>,
    stable_phases: u64,
    /// A number of conflicts in the first phase, and of ticks after that.
    switch: u64,
}

impl Default for Schedule {
    fn default() -> Schedule {
        Schedule {
            fast_glue: [Average::over(33.0); 2],
            slow_glue: [Average::over(1e5); 2],
            decision_rate: [Average::over(1e5); 2],
            reason_side: [Delay::default(); 2],
            ticks: [0, 0],
            restart: 0,
            reluctant: Reluctant::default(),
            reduce: FIRST_REDUCTION,
            tiers: [Tiers::default(), Tiers::default()],
            eliminate: 0,
            elimination_interval: ELIMINATION_INTERVAL,
            eliminations: 0,
            rephase: 0,
            rephased: [0, 0],
            only_stable: None,
            phase_start: 0,
            first_phase: None,
            stable_phases: 0,
            switch: 0,
        }
    }
}

impl Schedule {
    /// A new question starts, in focused mode.
    pub(crate) fn begin(&mut self, conflicts: u64) {
        self.restart = conflicts + RESTART_INTERVAL;
        self.rephase = conflicts + REPHASE_INTERVAL;
        self.rephased = [0, 0];
        self.eliminate = conflicts + self.elimination_interval;
        self.eliminations = 0;
        self.reluctant = Reluctant::default();
        self.phase_start = self.ticks[0];
        self.first_phase = None;
        self.stable_phases = 0;
        self.switch = conflicts + FIRST_PHASE;
    }

    /// Whether it's time to leave the current mode. If so, the limit for the next
    /// one is set.
    pub(crate) fn switch_mode(&mut self, stable: bool, conflicts: u64) -> bool {
        if let Some(only) = self.only_stable {
            return stable != only;
        }
        let mode = usize::from(stable);
        let first_phase = match self.first_phase {
            Some(_) if self.ticks[mode] <= self.switch => return false,
            None if conflicts <= self.switch => return false,
            Some(ticks) => ticks,
            None => (self.ticks[0] - self.phase_start).max(1),
        };
        self.first_phase = Some(first_phase);
        // Both modes get the same amount of work, and later phases are longer.
        let length = first_phase * (self.stable_phases + 1).pow(2);
        self.stable_phases += u64::from(!stable);
        self.switch = self.ticks[1 - mode] + length;
        true
    }

    /// A clause was learned.
    pub(crate) fn learned(&mut self, stable: bool, glue: u32) {
        let mode = usize::from(stable);
        self.fast_glue[mode].update(f64::from(glue));
        self.slow_glue[mode].update(f64::from(glue));
        if stable {
            self.reluctant.conflict();
        }
    }

    /// Whether recent clauses are worse than usual (Biere and Fröhlich,
    /// "Evaluating CDCL Restart Schemes", POS 2015).
    pub(crate) fn glue_is_high(&self) -> bool {
        self.fast_glue[0].value >= RESTART_MARGIN * self.slow_glue[0].value
    }

    pub(crate) fn restarted(&mut self, conflicts: u64) {
        self.restart = conflicts + RESTART_INTERVAL;
    }

    pub(crate) fn rephased(&mut self, stable: bool, conflicts: u64) {
        self.rephased[usize::from(stable)] += 1;
        let total = self.rephased[0] + self.rephased[1];
        self.rephase = conflicts + REPHASE_INTERVAL * (total + 1);
    }

    pub(crate) fn reduced(&mut self, conflicts: u64, irredundant: usize) {
        let mut delta = REDUCTION_INTERVAL * (conflicts as f64).sqrt();
        if irredundant > 100_000 {
            delta *= (irredundant as f64 / 1e4).log10();
        }
        self.reduce = conflicts + (delta as u64).max(1);
        self.tiers.iter_mut().for_each(Tiers::update);
    }

    pub(crate) fn eliminated(&mut self, conflicts: u64) {
        self.eliminations += 1;
        self.eliminate = conflicts + self.elimination_interval.max(1) * (self.eliminations + 1);
    }

    /// A conflict used a clause with this glue.
    pub(crate) fn used(&mut self, stable: bool, glue: u32) {
        let tiers = &mut self.tiers[usize::from(stable)];
        tiers.uses[(glue as usize).min(MAX_COUNTED_GLUE)] += 1;
    }

    /// Clauses with a low glue stay anyway, so counting again is a waste.
    pub(crate) fn is_worth_recounting(&self, glue: u32) -> bool {
        glue > self.tiers[0].first.min(self.tiers[1].first).div_ceil(2)
    }
}

/// Which glues are good enough to keep a clause for longer. Half of all uses
/// are of clauses in the first tier, and nine tenths of clauses in the first two
/// (Kissat measures it like this too).
#[derive(Clone)]
pub(crate) struct Tiers {
    pub(crate) first: u32,
    pub(crate) second: u32,
    uses: [u64; MAX_COUNTED_GLUE + 1],
}

impl Default for Tiers {
    fn default() -> Tiers {
        Tiers { first: 2, second: 6, uses: [0; MAX_COUNTED_GLUE + 1] }
    }
}

impl Tiers {
    fn update(&mut self) {
        let total: u64 = self.uses.iter().sum();
        if total < MIN_COUNTED_USES {
            return;
        }
        let glue_at = |percent: u64| {
            let mut sum = 0;
            let reached = |&uses: &u64| {
                sum += uses;
                sum * 100 >= total * percent
            };
            self.uses.iter().position(reached).expect("all uses are 100 percent") as u32
        };
        self.first = glue_at(50).max(1);
        self.second = glue_at(90).max(self.first + 1);
    }
}

/// Knuth's "reluctant doubling": after 1, 1, 2, 1, 1, 2, 4, ... periods. It is
/// the sequence of Luby, Sinclair and Zuckerman ("Optimal Speedup of Las Vegas
/// Algorithms", 1993).
#[derive(Clone)]
pub(crate) struct Reluctant {
    u: u64,
    v: u64,
    left: u64,
    due: bool,
}

impl Default for Reluctant {
    fn default() -> Reluctant {
        Reluctant { u: 1, v: 1, left: Reluctant::PERIOD, due: false }
    }
}

impl Reluctant {
    const PERIOD: u64 = 1024;
    const MAX: u64 = 1 << 20;

    fn conflict(&mut self) {
        if self.due {
            return;
        }
        self.left -= 1;
        if self.left > 0 {
            return;
        }
        if self.u & self.u.wrapping_neg() == self.v {
            (self.u, self.v) = (self.u + 1, 1);
        } else {
            self.v *= 2;
        }
        if self.v >= Reluctant::MAX {
            (self.u, self.v) = (1, 1);
        }
        self.left = self.v * Reluctant::PERIOD;
        self.due = true;
    }

    /// Whether a restart is due. Asking takes it.
    pub(crate) fn take(&mut self) -> bool {
        std::mem::take(&mut self.due)
    }
}

/// Tries something less and less often, for as long as it isn't worth it.
#[derive(Clone, Copy, Default)]
pub(crate) struct Delay {
    interval: u32,
    left: u32,
}

impl Delay {
    /// Whether to skip it this time.
    pub(crate) fn is_waiting(&mut self) -> bool {
        let waiting = self.left > 0;
        self.left -= u32::from(waiting);
        waiting
    }

    pub(crate) fn tried(&mut self, worthwhile: bool) {
        self.interval = if worthwhile { self.interval / 2 } else { self.interval + 1 };
        self.left = self.interval;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reluctant_doubling_gives_the_known_sequence() {
        let mut reluctant = Reluctant::default();
        let mut gaps = Vec::new();
        let mut gap = 0;
        while gaps.len() < 9 {
            reluctant.conflict();
            gap += 1;
            if reluctant.take() {
                gaps.push(gap / Reluctant::PERIOD);
                gap = 0;
            }
        }
        assert_eq!(gaps, [1, 1, 2, 1, 1, 2, 4, 1, 1]);
    }

    #[test]
    fn a_delay_grows_with_each_failure() {
        let mut delay = Delay::default();
        let mut skipped = Vec::new();
        for _ in 0..3 {
            delay.tried(false);
            skipped.push(std::iter::from_fn(|| delay.is_waiting().then_some(())).count());
        }
        assert_eq!(skipped, [1, 2, 3]);
        delay.tried(true);
        assert!(delay.is_waiting() && !delay.is_waiting());
    }

    #[test]
    fn both_modes_get_the_same_work() {
        let mut schedule = Schedule::default();
        schedule.begin(0);
        schedule.ticks[0] = 500;
        assert!(!schedule.switch_mode(false, FIRST_PHASE));
        assert!(schedule.switch_mode(false, FIRST_PHASE + 1));
        schedule.ticks[1] = 500;
        assert!(!schedule.switch_mode(true, 5000));
        schedule.ticks[1] = 501;
        assert!(schedule.switch_mode(true, 5000));
        assert_eq!(schedule.switch, 500 + 4 * 500);
    }
}
