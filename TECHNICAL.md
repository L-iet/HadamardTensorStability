# Build, provenance, and formalization guide

This document contains the reproducibility and submission details for the mathematics introduced in the [README](README.md) and [further results](RESULTS.md).

## What the formalization covers

The public Lean development covers **36 of 36 principal manuscript results**. A principal result is one of the statements tracked in the paper-to-code correspondence, rather than a count of all supporting lemmas. The complete correspondence is in [paper/ALIGNMENT.json](paper/ALIGNMENT.json); [submission/SCOPE.json](submission/SCOPE.json) specifies which results are included in the prepared submission.

The labels in those files are bookkeeping identifiers. The prefixes refer to the projects: TS means tensor stability, PG phase geometry, CT completion theory, and E entropy designs. RH means the Riemann hypothesis; GRH means its generalized version. These hypotheses occur only in statements explicitly identified as conditional. They distinguish statements and their proof status; they are not additional mathematical hypotheses. The final table below explains each label by its theorem title. Proof development is currently paused.

Every principal result listed for this paper has a public Lean proof.

## Build the proofs

Install Lean through elan, then run from this repository:

```sh
lake exe cache get
lake build
```

The toolchain is Lean **4.35.0**, with mathlib and its dependencies pinned in `lean-toolchain` and `lake-manifest.json`. Lake is Lean's build tool; mathlib is the community mathematics library. Downloading its cache avoids recompiling the library.

For a complete build and recorded axiom audit:

```sh
python scripts/record_verified_sources.py
python scripts/audit_mathlib_licenses.py
python -m pip install -r scripts/requirements-submission.txt
python scripts/validate_metadata.py
python scripts/check_submission.py
python scripts/check_submission_preparation.py
```

The recorder checks all configured proof and independent specification entry points. It records source hashes only after the ordinary builds and declaration audits succeed without input changes. An axiom audit checks every logical assumption on which a theorem depends. Only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` are allowed; they express propositional extensionality, classical choice, and soundness of quotients. No additional mathematical axioms or unfinished proofs are permitted in solution code.

The structure/scanner tests run before Lean setup in CI. Tests that use `.lake/` create their fixture parent themselves; they do not assume a downloaded cache or a previous build. No README, technical-guide, paper-disclosure wording, or abstract prefix is enforced by the theorem-coverage check. The guide above lists unfinished results for readers.

## Routine GitHub checks and official verification

The ordinary push/pull-request workflow runs structure/scanner tests, builds the Lean proofs, audits target axioms and pinned licenses, and validates metadata. It does not run Comparator, install its sandbox, or require a sandboxed comparison report. A standard GitHub runner may not provide the `nanoda_bin` executable that Comparator needs.

Full Challenge/Solution comparison remains available through the separate manually triggered **Official Palomar mechanical preflight** workflow and the comparison scripts below. Palomar registration still requires its official mechanical verification, including both Lean and NanoDa acceptance. A routine CI pass is not that verification.

### Independent statements and proof checking

Comparator is Lean's tool for comparing a submitted proof against an independently written statement. A `Challenge` module specifies statements using mathlib and core Lean; a `Solution` module supplies their proofs. Intentional placeholders occur only in the independent specification, which the solution must not import. They are not accepted proof dependencies.

The configurations below select groups of theorem statements and definitions. One configuration corresponds to one proposed Palomar entry, not automatically to every result in this paper. NanoDa is an independent proof checker; both it and Lean's own kernel must accept each group.

| Group | Configuration |
|---|---|
| Main statements | [comparator.json](comparator.json) |

For local diagnostics of a selected group:

```sh
python scripts/run_local_comparator.py --config comparator.json
```

Local reports are in `submission/local-comparator*-result.json`. A documentation-only rebinding may update the source inventory after a disclosure-check script changes; it records the previous published report, checks that all Lean sources, build inputs, and exported proof bytes are unchanged, and does not claim another kernel run. They record actual kernel acceptance, or explicitly identified reuse of earlier acceptance for byte-identical exports. Such reports do not establish sandboxed registry verification. Earlier tensor-stability and phase-geometry receipts do not record original checker-binary digests; that limitation remains disclosed in their evidence.

For sandboxed checks on a compatible Linux host with bubblewrap and the configured Lean/NanoDa checker executables installed:

```sh
python scripts/run_comparator.py
python scripts/check_submission_preparation.py --require-sandbox
```

Bubblewrap isolates the source build. The preparation check also validates source bindings, complete target audits, paper/PDF bindings, licenses, and metadata. `python scripts/check_submission.py --ready` is the stricter whole-paper gate: it additionally requires complete principal-result coverage, so it fails while any principal manuscript result remains unformalized.

## Paper and publication

The [current paper](paper/main.pdf), [LaTeX source](paper/main.tex), and [standalone source bundle](paper/source.tar.gz) accompany the proofs. Rebuild them with:

```sh
python scripts/build_paper.py
python scripts/refresh_paper_bundle.py
```

On Windows, set `HADAMARD_NATIVE_TEX=1` to use the installed native TeX engine. Paper and proof-source hashes are recorded separately. Text files use LF line endings; `.gitattributes` keeps Git's text representation consistent. Historical artifacts retain their original bytes.

The repository is published on GitHub on `main`. Use the full immutable commit hash when requesting verification. The manual **Official Palomar mechanical preflight** GitHub workflow invokes a pinned official verifier for a chosen configuration; it does not register or submit the project. [submission/PALOMAR_ENTRIES.txt](submission/PALOMAR_ENTRIES.txt) lists the available entries. Local preparation, official mechanical verification, editorial review, and registry acceptance are distinct steps. The prepared CI does not globally disable AppArmor restrictions.

## Dependencies, licenses, and historical material

The nine pinned dependency revisions and their permissive license evidence are recorded in [submission/mathlib-licenses.json](submission/mathlib-licenses.json). See [DEPENDENCIES.txt](DEPENDENCIES.txt) and [LICENSE](LICENSE). Public papers are cited as mathematical sources; access to a paper is not treated as permission to redistribute its code.

Original project code is Apache-2.0.

The `artifacts/` directory preserves earlier research proofs, experiments, data, and PDFs. It overlaps companion projects and is historical reference material, not an expansion of the current formalized claims. Its notice and snapshot describe that distinction. Generated `.lake/` files are disposable local build state and are excluded from Git.

## Theorem labels and public coverage

Each identifier below refers to a principal manuscript result. “Public proof” means its named Lean declarations are included in the configured public proof set; “Excluded” means the whole result is outside that set. Supporting lemmas do not change an excluded result’s status.

| Identifier | Mathematical statement | Coverage |
|---|---|---|
| `TS-001` | Tensor stability | Public proof |
| `TS-002` | Zeros and the strict moment comparison | Public proof |
| `TS-003` | Complex tangent trace | Public proof |
| `TS-004` | Finite-power trace test | Public proof |
| `TS-005` | Dimension-independent quartic stability bound | Public proof |
| `TS-006` | Finite tensor destabilization | Public proof |
| `TS-007` | Symmetric and skew trace sums | Public proof |
| `TS-008` | Strict moment inequality | Public proof |
| `TS-009` | Ratio selection without positivity of every denominator | Public proof |
| `TS-010` | Characterization by tensor stability | Public proof |
| `TS-011` | Strict eventual submultiplicativity | Public proof |
| `TS-012` | Rectangular row-orthonormal frames | Public proof |
| `TS-013` | An infinite family of strict quartic traps | Public proof |
| `TS-014` | Coordinate rotations can miss a descent direction | Public proof |
| `TS-015` | Exact reflection activation threshold | Public proof |
| `TS-016` | Two copies do not suffice | Public proof |
| `TS-017` | Trace-free activation | Public proof |
| `TS-018` | The descent is invisible to one-factor tangents | Public proof |
| `TS-019` | Independent factors cannot realize the lifted gain | Public proof |
| `TS-020` | An exactly stationary partial-trace extraction | Public proof |
| `TS-021` | How accurate an approximation would suffice | Public proof |
| `TS-022` | Subpolynomial envelope | Public proof |
| `TS-023` | Quantitative flatness | Public proof |
| `TS-024` | A quantitative endpoint correction | Public proof |
| `TS-025` | Quantitative determinant deficit | Public proof |
| `TS-026` | Signed trace selection | Public proof |
| `TS-027` | Algebraic trace rigidity | Public proof |
| `TS-028` | Entrywise variance foundations | Public proof |
| `TS-029` | Finite covariance foundations | Public proof |
| `TS-030` | Product-array energy | Public proof |
| `TS-031` | Exact reflection arithmetic | Public proof |
| `TS-032` | Quartic flatness and its exact equality case | Public proof |
| `TS-033` | Real subquadratic tensor characterization | Public proof |
| `TS-034` | Zero entries exclude local maxima (real subquadratic formulation) | Public proof |
| `TS-035` | Strict real-power matrix moment bridges | Public proof |
| `TS-036` | Elementary symmetric and skew matrix tangent traces | Public proof |
