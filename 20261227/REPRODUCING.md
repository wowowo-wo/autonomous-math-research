# Reproducing the results

For a full check, use Python 3.10 or later and the Lean 4.36.0 distribution. No additional Python packages or Mathlib checkout are needed. Run the commands below from the `20261227/` directory. From the repository root, first run `cd 20261227`. Supply the actual Lean binary, especially when a version manager selects different toolchains in temporary directories.

| Command | What runs |
| --- | --- |
| `python verify.py --quick` | SHA-256 comparison for the 109 files listed in the two project manifests |
| `python verify.py --tests` | The same comparison followed by five Python scripts |
| `python verify.py --lean /path/to/lean` | Hash checks, Python scripts and fresh Lean builds, one project at a time |

On Windows, use e.g. `python verify.py --lean "C:\Lean\bin\lean.exe"` with the installed path. A successful full run ends with `All requested checks passed`. Checking hashes only detects changes relative to the supplied manifests.

## Expected checks

* Lights Out checks the first seven members of the family and computes ranks directly for the first three. The separate counterexample script prints pairs (56, 0), (170, 36) and (3248, 36).
* Spider tests check 744 books and 93,480 allocations, 1,440 rank cases, and 898 small trees plus five additional examples against a separate calculation. Try `python spiders/P65/src/spider.py 2 5 5 5` for an example with cooling number 8.
* [Lights Out verifier](lights-out/verify_boyles.py) builds 13 modules. The counterexample uses compiled `native_decide` computations for 56 and 3248, so it also relies on Lean's compiler and runtime. The infinite family proof avoids these computations.
* [Spider verifier](spiders/verify.py) builds 74 modules including three shared modules in P63. The proof uses only standard Lean axioms. The correspondence between counted operations and a word RAM is explained in the [cost audit](spiders/P65/formal/CLOCK.md). Lean does not certify the Python implementation or its running time.

## Reading the output

The checks answer different questions. A matching hash means a file agrees with its manifest. A passing Python test confirms a finite calculation. A successful Lean build checks the proofs of the stated theorems and reports their axiom dependencies.

To inspect those dependencies, see the build logs for [Lights Out](lights-out/lean-check.log) and [spider graphs](spiders/lean-check.log). The verifiers compile in temporary directories without relying on those logs. For a single project, change to its directory and use the commands in its README.
