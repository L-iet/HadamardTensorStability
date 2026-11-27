# Response to the metadata review

## Material AI-assistance roles

`automation.methods` now distinguishes mathematical exploration/derivation and proof development, computation and Lean formalization/checking, and mathematical exposition/manuscript preparation. `automation.notes` points to the title-page author contribution footnote in the pinned `paper/main.tex` and the corresponding PDF title page. The recorded roles match that existing contribution account.

## Substantive mathematical and formalization provenance

`sources` now records *Sparse Multi-Base Representations and Asymptotic Existence of Hadamard Matrices* as a substantive mathematical source with relationship `adapts`. Its uniform quantitative gap theorem is identified as the input to the flatness, conditioning, and determinant consequences. The bundled manuscript is cited separately from its Lean implementation.

`related_formalizations` identifies the earlier HadamardBound Lean project at commit `971eea9a79de3e3977f03c9c4dabea01532e83c8`, with relationship `adapts`. All 116 incorporated canonical-LF source files match that pinned commit; `submission/baseline-source-provenance.json` and `BASELINE-LICENSE.txt` retain the detailed source and license evidence. This remains a standalone source port, not a runtime dependency on another checkout.

The approximate-Hadamard source is also marked `adapts`, with its substantive submatrix-repair and sign-rounding uses identified.

## Complete public abstract

`project.description` now also names the quantitative sign-matrix conditioning bounds approaching one and the subpolynomial logarithmic maximal-determinant deficit. It retains the existing tensor-stability, quantitative flatness, and quartic-trap summaries.

## Verification scope of this correction

No Lean statement, proof, selected declaration, permitted axiom, pinned build input, or paper/PDF changed. Metadata schema validation passed. Source inventories were refreshed with an explicit metadata-only revision record; original proof-check evidence and timestamps are retained. No local Lean build, Comparator run, or kernel replay was repeated for this correction.
