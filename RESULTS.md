# Further results

The [README](README.md) highlights three leading theorems. The tensor characterization appears in the opening theorem of the paper. The all-dimension bound is the theorem titled “Quantitative flatness”; the strict local minima are in “A quartic obstruction to a benign optimization landscape.”

## An exact finite activation threshold

For $`p>2`$, let $`A=2J_5/5-I_5`$ and $`R(p)=\frac35(\frac32)^{p-2}+\frac25`$. The first tensor power of $`A`$ whose $`p`$-energy Hessian has a negative direction is exactly

$$
k_-(p)=\left\lfloor\frac{\log(p-1)}{\log R(p)}\right\rfloor+1.
$$

This makes the loss of local stability explicit. At a singular-Hessian boundary the theorem does not infer local minimality.

## Additional proved results

- Explicit bounds on the finite tensor power at which a nonflat critical point acquires a direction of improving curvature.
- An exact activation threshold for tensor powers of the five-dimensional reflection matrix used above.
- Quantitative bounds for sign-matrix condition numbers and determinant deficits, using the subpolynomial Hadamard-gap estimate.
- Real and complex tangent identities, two-column curvature certificates, and quantitative flatness estimates.
- A full construction of the nearest projection onto the image of independent tensor factors.

The [paper](paper/main.pdf) supplies the definitions, hypotheses, proofs, and prior-work references. The following list names the additional principal results covered by the public Lean proofs; the [technical guide](TECHNICAL.md) explains the correspondence and separately identifies unfinished formalizations.

- Tensor stability.
- Zeros and the strict moment comparison.
- Complex tangent trace.
- Finite-power trace test.
- Dimension-independent quartic stability bound.
- Finite tensor destabilization.
- Symmetric and skew trace sums.
- Strict moment inequality.
- Ratio selection without positivity of every denominator.
- Characterization by tensor stability.
- Strict eventual submultiplicativity.
- Rectangular row-orthonormal frames.
- An infinite family of strict quartic traps.
- Coordinate rotations can miss a descent direction.
- Exact reflection activation threshold.
- Two copies do not suffice.
- Trace-free activation.
- The descent is invisible to one-factor tangents.
- Independent factors cannot realize the lifted gain.
- An exactly stationary partial-trace extraction.
- How accurate an approximation would suffice.
- Subpolynomial envelope.
- Quantitative flatness.
- A quantitative endpoint correction.
- Quantitative determinant deficit.
- Signed trace selection.
- Algebraic trace rigidity.
- Entrywise variance foundations.
- Finite covariance foundations.
- Product-array energy.
- Exact reflection arithmetic.
- Quartic flatness and its exact equality case.
- Real subquadratic tensor characterization.
- Zero entries exclude local maxima (real subquadratic formulation).
- Strict real-power matrix moment bridges.
- Elementary symmetric and skew matrix tangent traces.
