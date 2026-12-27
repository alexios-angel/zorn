# Instructions for AI assistants

- Run `./check` before you say that something works.
- A wrong `sat` or `unsat` is the worst fault that Zorn can have. Mend it before anything else, and
  keep the formula as a small test.
- When a limit, a timeout or an unsupported feature is in the way, answer `unknown` and give the
  reason. Refuse a feature by its name, with the file and the line. Never ignore it.
- Break new code on purpose, and see that a test notices.
- Crates depend on each other one way only, and no theory knows another. `zorn-solver` brings them
  together.
- No unsafe code, and no crate that compiles or links C. Only the Python crate may, for what PyO3
  needs.
- Port code only from projects whose licence allows it, and name the source in the file and in
  `NOTICE`. Never port from GPL code: read the paper instead.
- Other solvers are for tests. Zorn never calls one.
- Change the README when a command or its behaviour changes.

## Commits

- Hooks check each commit. When one is refused, read every line of the list, mend the message or
  the code, and commit again. Never use `--no-verify`.
- Write `area: do x` as the subject, at most 75 characters. Then say why the change is made, and
  after that what it does, wrapped at 72.
- Write for a reader who has this repository and nothing else. Name no step of a plan, no file that
  git does not track, and nothing that was said in a conversation.
- One logical change to a commit. Do not add a `Signed-off-by` line.
- End with `Co-Authored-By: <your model and version> <noreply@your-maker>`. Name the model, not the
  tool that runs it.
