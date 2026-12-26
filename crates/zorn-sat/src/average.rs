//! Running averages that forget old values.

/// An exponential moving average.
///
/// The first values would weigh too much, because the average starts at zero.
/// `update` corrects for that in the way of the ADAM optimiser (Kingma and Ba,
/// "Adam: A Method for Stochastic Optimization", ICLR 2015).
#[derive(Clone, Copy)]
pub(crate) struct Average {
    pub(crate) value: f64,
    biased: f64,
    keep: f64,
    /// `keep` to the power of the number of updates.
    bias: f64,
}

impl Average {
    /// An average over about `window` values.
    pub(crate) fn over(window: f64) -> Average {
        Average { value: 0.0, biased: 0.0, keep: 1.0 - 1.0 / window, bias: 1.0 }
    }

    pub(crate) fn update(&mut self, value: f64) {
        self.biased = self.keep * self.biased + (1.0 - self.keep) * value;
        self.bias *= self.keep;
        self.value = self.biased / (1.0 - self.bias);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_average_starts_at_the_first_value_and_follows_the_rest() {
        let mut average = Average::over(10.0);
        average.update(5.0);
        assert!((average.value - 5.0).abs() < 1e-9);
        (0..200).for_each(|_| average.update(1.0));
        assert!((average.value - 1.0).abs() < 1e-3);
    }
}
