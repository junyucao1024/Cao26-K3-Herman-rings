# Herman rings on projective K3 surfaces

Lean 4 formalization accompanying Junyu Cao, [*Dynamics on projective K3 surfaces: Herman rings*](https://arxiv.org/abs/2609.38013), arXiv:2609.38013.

[Independent statements](Challenge.lean) · [Proofs](K3HermanRings.lean) · [Solution](Solution.lean) · [Comparator targets](comparator.json) · [Palomar metadata](formalization.yaml) · [Proof audit](proof-audit.json)

## Build and check

Use [Elan](https://github.com/leanprover/elan) and Python 3.10 or newer on Linux or WSL. The [toolchain](lean-toolchain) and [Lake manifest](lake-manifest.json) pin Lean and the dependencies. Comparator requires Bubblewrap with user namespaces enabled.

```sh
lake exe cache get
LEAN_NUM_THREADS=2 lake build
python3 scripts/check.py --audit
python3 scripts/compare.py
```

The audit builds the libraries, compares the statements in separate environments and checks the dependencies and axioms of 19 targets and 69 supporting declarations. The [memory guard](scripts/limited.py) defaults to two Lean threads. Comparator uses Lean’s default kernel.

Only `Challenge.lean` contains deliberate proof placeholders. `Solution` imports the proofs independently. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Additional checks

```sh
python3 scripts/check.py
python3 scripts/check-lean-sources.py
python3 scripts/test_checks.py
python3 scripts/sources.py --packages
python3 scripts/paths.py
ruby scripts/validate-formalization.rb formalization.yaml
```

The Python scripts check the source fingerprint, scan the Lean modules, run negative tests, verify dependency notices and print proof paths. The Ruby validator checks the metadata against the pinned sources, proof audit and Comparator targets.

See [LICENSE](LICENSE), [NOTICE](NOTICE) and the [dependency notices](vendor-licenses/README.md).
