# Reproducing the results

Run these commands from the repository root with Python 3.10 or later and Lean 4.36.0. Both use only their standard distributions. Select `001` or `002` immediately after `verify.py` to check just one result. With no identifier, the verifier checks both.

```sh
python verify.py --quick
python verify.py --tests
python verify.py --lean /path/to/lean
```

The first command compares each result's files with its SHA-256 manifest. The second also runs the Python tests. The last runs both checks and compiles the proofs in empty temporary directories, checking the reported axioms. Supply the actual path to the Lean executable.



* Lights Out checks the first seven members of the family and computes ranks directly for the first three. The separate counterexample script prints pairs (56, 0), (170, 36) and (3248, 36).
* Spider tests check 744 books and 93,480 allocations, 1,440 rank cases, and 898 small trees plus five additional examples against a separate calculation. Try `python computational/002-spider-cooling/src/spider.py 2 5 5 5` for an example with cooling number 8.
* [Lights Out verifier](lean/AutonomousMath/LightsOut/verify.py) builds 13 modules. The counterexample uses compiled `native_decide` computations for 56 and 3248, so it also relies on Lean's compiler and runtime. The infinite family proof avoids these computations.
* [Spider verifier](lean/AutonomousMath/SpiderCooling/verify.py) builds 74 modules including three shared modules from the original P63 collection. The proof uses only standard Lean axioms. The correspondence between counted operations and a word RAM is explained in the [cost audit](lean/AutonomousMath/SpiderCooling/CLOCK.md). Lean does not certify the Python implementation or its running time.


## Manuscripts

Run `tectonic paper.tex` from the relevant preprint directory. Run `tectonic overview.tex` at the root to rebuild the overview. Tectonic may need access to its package bundle on the first run.
