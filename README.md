# Elastic Mathematics, 2023–2025

**Cassandra Gustafson · One comparison of 230 Lean statements**

When does a change in representation preserve an operation? The October 2023 material gives a way to test the question. A pair of reals can encode a base and an elasticity, a left and a right endpoint, or the full interval of possible values. The same printed numbers can then give different answers to a question about regrouping or distributing a product.

This edition brings the [two earlier proof files](https://github.com/SalienceCassandra/palomar-elastic-2023-2025/tree/49e64a21ba22a6e1d0a3a91817bbea6b713c8577) into a single [Solution](Solution.lean). The [Challenge](Challenge.lean) and [Comparator configuration](comparator.json) select all 230 statements together. The [source map](declaration-map.csv) and [statement-by-statement account](formalization.yaml) preserve the distinctions among the ten groups. Proofs of counterexamples establish the failure of the specified claim under the displayed hypotheses.

## The October 2023 comparison

### 1. Real base and elasticity

The October 5 message `366377fb` gives a pair a real base and a coefficient between zero and one, inclusive. Its reading is the base multiplied by one plus the coefficient. To add, take the sum of the readings as the new base and the sum of the coefficients as the new coefficient. To multiply, use the corresponding two products.

The operations commute. A product stays within the prescribed domain. A sum stays within it exactly when the coefficient sum is at most one. The proposed addition therefore fails closure, for example on two pairs with coefficient one. One might ask whether regrouping always works if all the intermediate pairs happen to be legal.

For the legal triple `(2, 0.1)`, `(3, 0.2)`, `(5, 0.3)` the exact outputs are

| First operation | Addition | Multiplication |
| --- | --- | --- |
| Combine the first two inputs | (14.04, 0.6) | (52.5096, 0.006) |
| Combine the last two inputs | (17.35, 0.6) | (54.5688, 0.006) |

Both calculations apply a new elasticity to the intermediate base. Different intermediate bases receive different adjustments. Every coefficient in the calculation stays within the prescribed interval. The eight `Archive.Pair` theorems include the domain criterion, each failed associative law, and the values of all four computations.

### 2. Products at matching endpoints

The October 6 message `95a8ddd6` multiplies left endpoints together and right endpoints together. For arbitrary real pairs, addition commutes and associates, and this product distributes over addition. However, using the ordered interval [−2,−1] twice gives the reversed endpoints (4,1). Both algebra and order matter when interpreting the result as an interval. See `Source23.early_rules` and `Source23.paired_is_not_closed`.

### 3. The full set of attainable values

Message `167af624` uses all four corner products. Two ordered real input intervals give ordered output endpoints for the sum and this product. The three theorems in `Elastic.RealRanges` yield the following conclusions.

* Every possible numerical sum or product lies within the respective stated interval, and every member of the respective interval is attained. The proof bounds interior products using the sign of the other factor. The image of the rectangle is connected under either continuous operation, so there are no gaps between the attained endpoints.
* Both operations commute and associate. Identifying the intervals with actual image sets allows the real-number laws to pass to the sets.
* In the unit interval the two matching endpoint products already give the entire numerical product range. The proposed e-AND in message `08fc5691` receives this numerical interpretation. Independence of events is a separate hypothesis in a probabilistic interpretation.

These interval laws are classical. Chapters 2 and 4 of [Moore, Kearfott and Cloud, *Introduction to Interval Analysis*](https://doi.org/10.1137/1.9780898717716) provide context. The purpose here is to determine which earlier proposals have those properties, including the specific calculation that defeats an unrestricted extension to signed endpoints. This comparison can be useful to specialists formalizing interval operations, partial domains or computations on numerical representations. No claim of historical priority is made.

### 4. Attainability for the scalar differential equation

Message `08fc5691` also considers the equation y′ = ky when k belongs to an interval. We specify one constant k per trajectory and one common initial value y₀. This interpretation is visible in the order of the quantifiers. For any real observation time t, the set of possible readings consists of every value between y₀ exp(lo t) and y₀ exp(hi t), with the endpoints sorted. The minimum and maximum account for negative times, negative initial values and degeneracy.

`Archive.ODE.solution_iff` proves the usual exponential solution and uniqueness. The proof uses an integrating factor. The theorem `endpoint_bounds` applies the extremal coefficients and `attainable_iff` uses continuity with respect to k to reach every intermediate value. Time-dependent coefficients are outside this statement.

### 5. What a distributed expression forgets

The October 6 transcript asks how distributivity should work with intervals. Two formulas appear in that transcript. Multiplying matching endpoints gives a coordinate identity. Using exact attainable sets instead leads to the following test.

For closed, nonempty real intervals A, B and C, one always has A(B+C) contained in AB+AC. Equality holds for **every** pair B,C exactly when A contains one point. If A is [l,u], choose B={1} and C={−1}. The left side is {0}. The right side contains u−l, since its two products can use different elements of A. Equality forces u=l. In the other direction there is only one multiplier and ordinary distributivity suffices.

The source raises the question. The quantified characterization is a separate derivation in this review.

`OriginalArithmetic.distributive_inclusion` and `OriginalArithmetic.full_distributivity_iff` formalize the inclusion and universal equality test. `Elastic.RealRanges.real_interval_ranges` supplies the link between the set expression and the two endpoints one would compute. These declarations can now be checked together with `Archive.ODE.attainable_iff`.

### A consequence for a measurement used more than once

The following derivation connects the preceding results. It is an explanatory calculation outside the 230 Lean targets. It makes explicit how much width an interval calculation can add merely by allowing a shared input to vary independently.

Fix an observation time and write $A=[m,M]$ for the attainable readings of the differential equation. Write $w=M-m$. Suppose several terms reuse the **same** reading $x$ from $A$, with fixed real weights $c_i$. The quantity $\sum_i c_i x$ has a range of width $w\left|\sum_i c_i\right|$. If each term instead chooses its own $x_i$ in the very same interval, the range of $\sum_i c_i x_i$ has width $w\sum_i |c_i|$. To see this, multiplication by a real weight scales an interval's width by its absolute value, and the widths of interval sums add. Thus the excess width is

$$
w\left(\sum_i |c_i|-\left|\sum_i c_i\right|\right)
=2w\min\left(\sum_{c_i>0} c_i,\sum_{c_i<0}(-c_i)\right).
$$

Both ranges have the same midpoint, so they coincide precisely when the interval is a singleton or all nonzero weights have the same sign. This supplies a direct test for a simplifier that distributes products in interval expressions. A cancellation with weights $+1,-1$ should give exactly zero when the same state is read twice. An implementation that loses that dependency returns $[-w,w]$. For the trajectories in the archive, $w=|y_0|\,|\exp(k_{hi} t)-\exp(k_{lo} t)|$. The excess can therefore be predicted before evaluating the expression, even at negative times or with a negative initial value. This use of interval dependency is classical in character. No priority claim is made for the formula.

## What is preserved by a map?

`Elastic.Source25.shift_allowed` allows the map $x\mapsto x+1$ under the stated continuity and order assumptions. `Elastic.Source25.arithmetic_failure` tests ordinary arithmetic on the output side. `OriginalArithmetic.transported_laws_iff` determines which operations a bijection would need on its codomain to preserve the original sum and product. In `OriginalArithmetic.real_arithmetic_dichotomy`, requiring the usual real operations on both sides leaves only the zero map and the identity. These are different answers to the same question when the permitted operations change.

## Which geometric observation is being made?

For positive a,b,c,d and respective exponential rates 0.5, 0.75, 1 and 1.25, a unique shared real parameter exists exactly when ac=b² and bd=c². Taking logarithms gives three consecutive equal differences. They all specify the same parameter, 4(log a−log b). This calculation leaves projected meetings on different turns open.

The December material distinguishes equal radii, a gap between two fixed angles, a radial integral, polar arc length and equality of two samples. In `Archive.Spiral.fixedAngularGap` the derivative with respect to amplitude vanishes. In `Archive.Spiral.radialIntegral` the radial integral depends affinely on amplitude. The coefficient is the integral of the unperturbed radius times a sine. `Archive.Spiral.positiveResponse` gives an interval on which the coefficient is positive. `Archive.Spiral.radialIsNotArc` separates this measurement from the integrated polar speed. Those distinctions matter when interpreting a change in the plotted shape.

For 1,000 endpoint-inclusive angles across two turns, being one full turn apart would require $2(i-j)=999$. `Archive.Spiral.sampledTurnImpossible` rules that out. A separate collision in `Archive.Spiral.repeatedSample` shows that a coordinate alone cannot always recover a label.

The November 2024 display uses 2ⁿ and n³(1+ε sin(n/10)). Within n=1 through 20, equality for some real ε in [0,1] is possible precisely at n=10 or n=11. The two crossings lie strictly between adjacent hundredths. On the ideal grid from 0 through 1 in steps of 0.01, all 101 settings miss every equality. The fragment gives the step and maximum. The grid analysis takes zero as its lower bound. This says nothing about the computational cost of an algorithm.

In `Elastic.TheChart.stepCrossing` the two settings lie strictly between 0.02 and 0.03, and between 0.60 and 0.61, respectively. An exact grid equality test misses the crossings while a test for a reversal in order detects both. One therefore needs to specify which observation the program records before interpreting an empty list of equalities.

## Scope of all ten groups

| Original group | Targets | Question or scope |
| --- | ---: | --- |
| Pairs, intervals and attainable values | 16 | Three arithmetic rules from October 2023 are examined separately. The real pair operations fail associativity on legal inputs. Multiplying matching endpoints can reverse order for negative intervals. Four-corner multiplication gives the exact attainable interval, commutes and associates. A related theorem identifies all attainable values at fixed time for a scalar differential equation with a common initial value and a constant coefficient chosen from a closed interval. |
| Sets, domains and closure | 34 | This collection checks proposed elementary structures, their domain restrictions, and explicit failures of structural claims in 2023 records. It includes statements about finite sets, ordered endpoints, discrete examples, optimization and closure. |
| Preservation of operations and limits | 26 | These declarations trace which properties of a real-valued representation follow from continuity, order, surjectivity and compatibility. They also record witnesses against unrestricted transfer of arithmetic and differential operations. |
| Matrices and perturbations | 23 | Finite matrix tests include identities, singularity, uniqueness and rank. The counterexamples specify a dimension and show why a proposed implication needs additional hypotheses. |
| Spiral geometry and sampling | 26 | The checks distinguish an angular separation, a radial integral and polar arc length. They test sensitivity to amplitude, the sign of the response, discrete sampling, rotational formulas and geometric representations. |
| Rates and changes of scale | 20 | These statements examine analytic growth formulas and discrete thresholds. They include clamped logarithmic modulation, derivative signs, unit conversions under explicit rounding assumptions and implications of an inequality for gaps. |
| Spectral and continuum models | 12 | This group examines finite matrix and scalar computations, consequences of a posited uniform bound, and examples testing which continuum conclusions follow from local conservation. |
| Digit indices and coordinates | 17 | This group checks finite positions, scaling, arithmetic on digit samples, a rotation, and discrete counts in archived examples. It separates measured outputs from exact consequences of specified index and coordinate rules. |
| Series, transformations and finite patterns | 18 | These checks distinguish the composition of zeta with a changed argument from stronger claims about its zeros. The other results inspect finite lattice counts, a successor map, finite shell supports and probability estimates. |
| Distributivity, intersections, slider and trace tests | 38 | When do interval products distribute, when do four spirals meet, which grid samples detect a crossing, and when are the trace pairs consistent? |
| **All groups** | **230** | One set of comparison targets |

The ten groups retain distinct mathematical models. For example, `Elastic.SpiralTable.growth` compares a ten-term expression at two arguments under a common nonnegative coefficient sequence. `Elastic.SpiralTable.printedPairs` applies that comparison to the listed pairs. No inference about the original operator follows without establishing the coefficient assumption. The continuum and spectrum examples likewise retain their explicit assumptions.

## Source register and attribution

The [earlier revision](https://github.com/SalienceCassandra/palomar-elastic-2023-2025/tree/49e64a21ba22a6e1d0a3a91817bbea6b713c8577) contains a root proof module with 192 targets and a second module under `Further` with 38. The two modules use the same Lean and Mathlib revisions. Their common import list, module introductions, file positions and grouping have changed in this edition. Both mathematical proof bodies are present in full from their first public sections onward. The Challenge places the original statements in a single module, with explanatory comments and placeholders for the corresponding proofs. No other source repository is needed to build the mathematics apart from the pinned dependencies.

Each row of [declaration-map.csv](declaration-map.csv) gives a theorem name, current statement and proof lines, both source locations in the earlier revision, and historical references when available. In [formalization.yaml](formalization.yaml), search that name in `alignment.statements` to find a plain-language explanation and the interpretation used. The structured sources describe private conversations and excerpts, including the dates available to the investigation. The archive contains user messages, model responses, quoted passages, programs and document extractions. A message's sender can differ from the author of quoted material. The dates refer to the mathematical material and its recovery. The Lean review came later.

Cassandra Gustafson directed the inquiry. OpenAI models contributed substantial mathematical reasoning, formalization, proof scripts, checks and exposition. The source-to-Lean interpretation still requires judgment, particularly when an extraction omits notation. Some declarations are auxiliary facts or tests of a specific numerical example. This edition covers the complete set of 230 comparison targets in the earlier public revision. It makes no claim to have formalized every historical passage, or to have established priority for classical results.

## Reproduce the comparison

Use Lean 4.37.1 with the committed Lake manifest and the supported Comparator environment. Run these commands from the repository root.

```sh
lake exe cache get
lake build
lake comparator --config comparator.json
```

The solution contains the proofs. The intentional `sorry` placeholders in the Challenge allow Comparator to compare the submitted statements against them. Review the comparison, axiom and kernel results separately from the historical interpretation. The [license](LICENSE) applies to this development. The private conversations remain outside the repository.
