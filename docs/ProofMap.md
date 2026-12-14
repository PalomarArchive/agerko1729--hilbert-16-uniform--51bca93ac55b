# From the ODE to the uniform bound

The public target is [`Hilbert16.ODE.degree_uniform`](../Challenge.lean). Its type, [`Hilbert16.ODE.Uniform`](../Hilbert16/ODE.lean), expands to

```lean
∀ d : ℕ, 1 ≤ d → ∃ B : ℕ, ∀ P Q : MvPolynomial (Fin 2) ℝ,
  P.totalDegree ≤ d → Q.totalDegree ≤ d →
    {S : Set (ℝ × ℝ) | Hilbert16.ODE.LimitCycle P Q S}.encard ≤ B
```

The location of `∃ B` matters. The bound is chosen before either polynomial, so it works simultaneously for all real choices of their coefficients. `LimitCycle` requires a nonconstant solution on the whole real line with a positive period. Its image `S` must have an open neighbourhood containing no other whole periodic orbit. Repeated parametrizations of the same image count once. The extended cardinality `encard` of an infinite set is `⊤`.

[`Solution.lean`](../Solution.lean) gives the proof. Internally, [`theoremA`](../Hilbert16/Main.lean) uses the orbit definitions from the bundled Dulac library. These expand to the same conditions as the ODE statement. [`theoremA_iff`](../Hilbert16/Statement.lean) identifies the assertion with finiteness of the Hilbert number `H d` for every positive degree. `H_finite` extends it to degree zero. The theorem gives no numerical estimate in general degree and does not classify the relative positions of the cycles.

## How the proof works

Start with any finite selection of cycles. A dilation puts them in the open square $(−1,1)^2$. A single small rotation of the field produces at least as many hyperbolic orbits there. The degree stays within the original bound. Thus a uniform bound for these hyperbolic orbits bounds the size of every finite selection in the plane, even before one knows the total number of cycles is finite.

For each degree, finitely many charts describe passage through the square. Except for a uniformly bounded number of orbits, a cycle is represented by a finite sequence of passage and connector labels, called a *word*. There are only finitely many possible words. A matching system for each word expresses that its successive endpoints fit together cyclically. Hyperbolicity gives full rank at the represented solutions. Analytic continuation shows that a connected component of a regular chart cannot represent two distinct cycles.

The remaining problem is to bound the number of such components uniformly in the polynomial coefficients. The counting principle reduces this to *hereditary finiteness*. Each fixed system obtained by the allowed operations on a matching system must have only finitely many isolated solutions, even when the former parameters are variables.

Suppose there were infinitely many. Introduce locally unique auxiliary variables and consider a sequence of distinct solutions. If the effective arguments converge, analytic extension and a local finiteness theorem give a contradiction. Otherwise, order the diverging scales on a subsequence. This ordered list of scales is the *flag*. The derived equations reduce on the flag to a scalar equation, with the same local zeros at the selected points. Leading terms, implicit changes of variables and rescalings allow an induction on dimension and order of vanishing. It rules out isolation along the sequence.

## Main dependency chain

The first three rows build the analytic input. The other rows show how that input yields the geometric bound. Names below are in `Hilbert16`, and `Bridge` abbreviates `Interior.Bridge`.

| Lean entry point | What it supplies |
| --- | --- |
| [`Bridge.supply_source`](../Hilbert16/Flags/Intrinsic/Bound.lean) | The atlas can use transfer functions whose derivatives at independent arguments belong to the [source rings](../Hilbert16/Flags/Intrinsic/Source.lean). |
| [`Flags.RealProfile.transitions`](../Hilbert16/Flags/RealTransitions.lean) and [`Transitions.registry`](../Hilbert16/Flags/Intrinsic/TriangularRegistry.lean) | Construct an [`AxisRegistry`](../Hilbert16/Flags/Intrinsic/AxisRegistry.lean). Affine initial graphs have the required tests. Regular scalar solves preserve them. On the resulting graphs they give analytic operations and a first nonzero term or local vanishing. |
| [`Bridge.initial_of_protocol`](../Hilbert16/Flags/Intrinsic/Initial.lean) and [`Bridge.initial_source`](../Hilbert16/Main.lean) | The registry supplies a [protocol](../Hilbert16/Flags/Intrinsic/Protocol.lean). Its derivative, parameter and width rules suffice for [recursive elimination](../Hilbert16/Insertion/First/Reopening.lean) in the source rings. |
| [`Bridge.tests_of_channels`](../Hilbert16/Insertion/ApplyChannels.lean), [`Bridge.elimination`](../Hilbert16/Interior/BridgeFinal.lean) and [`atlasElimination`](../Hilbert16/Main.lean) | Elimination applies to all derived systems of the words of an atlas selected for this degree. |
| [`Continuation.Eliminable.hereditary`](../Hilbert16/Elimination/Application.lean) and [`AtlasElimination.systems`](../Hilbert16/Elimination.lean) | An infinite sequence of distinct isolated solutions contradicts elimination. This proves hereditary finiteness for the required systems. |
| [`Assembly.Prepared.matching`](../Hilbert16/Assembly.lean) and [`Family.degreeBound`](../Hilbert16/Matching.lean) | Coverage, separation and hereditary finiteness give the bound (3.8). It is the exceptional count plus a sum over words and regular charts. |
| [`theoremA_of_elimination`](../Hilbert16/Elimination.lean) and [`theoremA`](../Hilbert16/Main.lean) | `atlasElimination` supplies the premise in every degree. The resulting theorem has type `Hilbert16.TheoremA` with no extra hypotheses. |
| [`ODE.uniform`](../Hilbert16/Main.lean) and [`ODE.degree_uniform`](../Solution.lean) | Lean accepts `theoremA` directly as a proof of `ODE.Uniform`. The solution gives this proof under the name used by the challenge. |

## Why the analytic tests survive a change of variables

Controlling the zeros of a function requires estimates for the remainder of its formal expansion. The proof keeps a tree of coefficient functions and estimates the error when passing from a parent to its children. A test may follow a single ray or a moving family. Each transition specifies the two inputs at which to evaluate the parent and child. After an implicit solve, the ordinary coordinates at those inputs can differ.

The [register](../Hilbert16/Flags/Register.lean) specifies where to check derivatives and where to check transitions. A [gate](../Hilbert16/Flags/Intrinsic/PanelGate.lean) selects sufficiently large widths, sufficiently late starting points and sufficient accuracy. Adding [observations of both sides](../Hilbert16/Flags/Variations/Observed.lean) of a transition gives local derivative estimates for each input. The [data saved at a solve](../Hilbert16/Flags/ProfileArchive.lean) include the derivative of its defining equation in the solved direction and its derivatives in a basis of ordinary directions.

For any one direction, the proof inserts an [intermediate register](../Hilbert16/Flags/Variations/Thread.lean) between two successive gates. It contains short translations of each new junction and retains all the earlier derivative tests. A further sufficiently short translation stays in this family. This lets the proof [differentiate to every finite order](../Hilbert16/Flags/Variations/ThreadDerivative.lean) on a single family, then [transport the resulting expansions](../Hilbert16/Flags/Variations/ThreadCarry.lean) through a regular solve. The resulting statements on the real axis are what the elimination induction needs.

## Alternative sufficient conditions

Several reductions in the library have stronger or different premises. The main theorem is unconditional. A direct proof of `MatchingHypothesis d`, called the open obligation in `Matching.lean`, is `Assembly.matching_of_prepared (atlasElimination d).systems`.

- [`theoremA_of_cyclic_finiteness`](../Hilbert16/GeometricMatching.lean) asks for hereditary finiteness of the systems in a particular atlas selected in advance. The main proof [chooses an atlas with the required transfer representations](../Hilbert16/Interior/BridgeAtlas.lean).
- [`Bridge.theoremA_of_initial_elimination`](../Hilbert16/Interior/SectorSupply.lean) and [`Bridge.theoremA_of_graph_rules`](../Hilbert16/Interior/GraphSupply.lean) use the mobile rings. The main proof establishes `InitialElimination sourceRings` for the transfer functions and operations used by the selected atlas. It does not require elimination for all elements of `mobileRings`.
- [`theoremA_of_prepared_tests`](../Hilbert16/Continuation.lean) uses [flat holomorphic paths](../Hilbert16/Continuation/Reduction.lean) for derived systems with escaping arguments. The main proof uses the local zero sets in [`Enlargement.AdmitsElimination`](../Hilbert16/Elimination/Application.lean). Quasianalyticity still enters the first-term and local-vanishing tests.
- [`Bridge.theoremA_of_axisRegistry`](../Hilbert16/Flags/Intrinsic/RegistryBound.lean) packages the same chain of implications in a single theorem taking an `AxisRegistry` as input. [`Bridge.theoremA_of_registry`](../Hilbert16/Flags/Intrinsic/RegistryBound.lean) uses a separate [registry](../Hilbert16/Flags/Intrinsic/Registry.lean). The proof uses `AxisRegistry`, which records the analytic tests at the real probes of each graph.

## Manuscript cross-reference

The section and item numbers refer to the anonymous private manuscript on which the formalization is based. The manuscript is not distributed with the project. The links lead to Lean files that can be read independently, grouped by subject. Some give alternative reductions whose premises are described in the table.

- [Counting and reduction to hyperbolic orbits](#counting-and-reduction-to-hyperbolic-orbits)
- [Flags, holomorphic estimates and uniqueness](#flags-holomorphic-estimates-and-uniqueness)
- [Implicit equations and changes of variables](#implicit-equations-and-changes-of-variables)
- [Elimination on a sequence](#elimination-on-a-sequence)
- [Model passages](#model-passages)
- [Subdivision, cyclic matching and final assembly](#subdivision-cyclic-matching-and-final-assembly)

### Counting and reduction to hyperbolic orbits

| Manuscript | Lean entry points | Scope |
| --- | --- | --- |
| §1.1 | [Statement](../Hilbert16/Statement.lean), [Reduction](../Hilbert16/Reduction.lean) | Counts orbit images in the plane. Proves equivalence with finiteness of H(d) and the affine case H(1) = 0. |
| §§3.1–3.2 | [Datum.counting_of_HF](../Hilbert16/Counting.lean) | Bounds the number of connected components of regular fibres using positive margins, derived systems, a generic tilt, constrained critical points and regular curves. |
| §§3.3–3.5 | [realize_hyperbolic](../Hilbert16/Rotation.lean), [Rescale](../Hilbert16/Rescale.lean), [Matching](../Hilbert16/Matching.lean) | Rotates a finite selection of orbits with a common sign. Dilation, maximal minors and the matching bound preserve uniformity in the degree. |
| §§3.6–3.7, 14.6 | [Clearing](../Hilbert16/Clearing.lean), [Structural](../Hilbert16/Structural.lean), [Extensions](../Hilbert16/Continuation/Extensions.lean) | Clears denominators and proves finiteness near analytic extension points. Auxiliary variables, including logarithms and exponentials, may be unbounded. |

### Flags, holomorphic estimates and uniqueness

| Manuscript | Lean entry points | Scope |
| --- | --- | --- |
| §§4.1–4.4 | [Flags](../Hilbert16/Flags.lean) | Extracts a subsequence with ordered scales and independent coordinates. Controls phases, nesting and margins on the resulting complex domains. |
| Items 4.29–4.36, §7 | [Exponent](../Hilbert16/Flags/Exponent.lean), [Parent](../Hilbert16/Flags/Parent.lean), [CoefficientRoot](../Hilbert16/Flags/CoefficientRoot.lean) | Uses Hahn series whose supports are finite below each cutoff at a given level. An invertible central Jacobian determines the formal implicit coefficients uniquely. |
| §§4–7 | [RegularLayout](../Hilbert16/Flags/RegularLayout.lean), [BoundedRead](../Hilbert16/Flags/BoundedRead.lean), [Convergent](../Hilbert16/Elimination/Convergent.lean) | For convergent analytic expressions on a flag, gives signed expansions, estimates of ordinary derivatives and direct elimination of escaping isolated zeros. |
| §§5–6 | [CauchyGreen](../Hilbert16/CauchyGreen.lean), [Maximum](../Hilbert16/Maximum.lean) | Uses the Cauchy transform and two holomorphic barriers to bound weighted errors and prove uniqueness of a flat holomorphic function. |
| Items 5.4–5.23 | [Defects](../Hilbert16/Defects.lean), [Gluing](../Hilbert16/Gluing/Costs.lean) | Bounds the errors of cutoffs and joins, including changes of normalization, with a separate support for each error. |
| Items 5.24–5.25 | [Proxy](../Hilbert16/CauchyGreen/Proxy.lean), [LogBounds](../Hilbert16/CauchyGreen/LogBounds.lean), [Sides](../Hilbert16/CauchyGreen/Sides.lean) | Controls the size and derivatives of a holomorphic correction, its logarithm and the sides of the perturbed domain. |
| §§6.1–6.6 | [Inner](../Hilbert16/Maximum/Inner.lean), [Hyperbolic](../Hilbert16/Maximum/Hyperbolic.lean), [Chart.root_zero](../Hilbert16/Expansion/Quasianalytic.lean) | Proves quasianalyticity by induction on the number of scales once the error and growth estimates hold on one test. |
| Items 6.15–6.25 | [Passage](../Hilbert16/Passage.lean), [Window](../Hilbert16/Maximum/Window.lean), [Zone](../Hilbert16/Expansion/Zone.lean) | Proves estimates near the sides and on the transition zones. These control propagation of the expansion and agreement of the lateral limits. |
| §§6–7 | [Realization](../Hilbert16/Realization.lean), [TestPath.Expands.vanishingTest](../Hilbert16/Realization/Root.lean) | Constructs the gluing estimates at every order on an individual path. For families with receding starting points, transfers estimates from the separate regions to their overlap. |
| Lemmas 6.29–6.30 | [Trial](../Hilbert16/Implicit/Trial.lean), [Regular](../Hilbert16/Implicit/Regular.lean), [Wirtinger](../Hilbert16/Implicit/Wirtinger.lean), [Seam](../Hilbert16/Implicit/Seam.lean) | Solves real and complex implicit equations on varying convex domains and compares the solutions and their derivatives along the real axis. |
| §§7–8 | [CertifiedOperation](../Hilbert16/Flags/CertifiedOperation.lean), [NearIdentity](../Hilbert16/Flags/NearIdentity.lean) | Supports holomorphic substitution on represented expansions. Near the selected points, a represented real function vanishes locally or has a first signed term. |
| §§6–7 | [MaskFormula](../Hilbert16/Flags/MaskFormula.lean), [Differentiate/Iterate](../Hilbert16/Flags/Differentiate/Iterate.lean), [Segment/AtMotion](../Hilbert16/Flags/Segment/AtMotion.lean) | Uses local holomorphic approximations to differentiate coefficient trees and to compare expansions with their actual weights on moving overlaps. |
| §§6–7 | [MasterDecay](../Hilbert16/Flags/MasterDecay.lean), [BeltDecay](../Hilbert16/Flags/BeltDecay.lean) | Estimates the failure of holomorphy caused by gluing successive implicit solutions. |
| §§6–7 | [LineAgreement](../Hilbert16/Flags/LineAgreement.lean), [SeamTests](../Hilbert16/Flags/SeamTests.lean), [TraversalCenter](../Hilbert16/Flags/TraversalCenter.lean) | From compatible radial and real tests, obtains agreement of lateral germs, local vanishing or a first term, and exclusion of negative orders for bounded functions. |
| Def. 4.36, §§7–8 | [LateralFormal](../Hilbert16/Flags/LateralFormal.lean), [MoveOrder](../Hilbert16/Flags/MoveOrder.lean), [ProfileOrders](../Hilbert16/Flags/ProfileOrders.lean) | Tracks the two terminal analytic germs separately. An unresolved restriction would force an infinite sequence of strictly increasing orders after subtracting multiples of the pivot. |
| Lemmas 8.38, 8.88 | [identity_of_tests](../Hilbert16/Continuation/Identity.lean) | Derivatives in all directions along one analytic path can force a local identity and vanishing on the whole connected component. |

### Implicit equations and changes of variables

| Manuscript | Lean entry points | Scope |
| --- | --- | --- |
| §§7–8 | [GermSolution](../Hilbert16/Flags/GermSolution.lean), [GraphLanguage](../Hilbert16/Flags/GraphLanguage.lean) | An invertible central Jacobian gives local implicit solutions for the stated class of germs. Closure and leading-term properties supply the lower stages of elimination. |
| §§7–8 | [PhysicalInitial](../Hilbert16/Flags/PhysicalInitial.lean), [BoundedRecovery](../Hilbert16/Flags/BoundedRecovery.lean), [CoreContact](../Hilbert16/Flags/CoreContact.lean) | Differentiates signed input expressions. Bounded expressions have no negative terms on a complex neighbourhood, and regular solutions agree there with the analytic implicit solution. |
| §§6–7 | [ScalarTrial](../Hilbert16/Flags/ScalarTrial.lean), [ScalarPath](../Hilbert16/Flags/ScalarPath.lean), [ResponseBridge](../Hilbert16/Flags/ResponseBridge.lean) | Expands the displacement of a scalar root and the value at the displaced root, given coefficient representatives and estimates on the trial segment. |
| Prop. 7.44 | [Exchange](../Hilbert16/Flags/Exchange.lean), [CrossAssembly](../Hilbert16/Flags/CrossAssembly.lean) | Constructs a common expansion after substitution at two different inputs. It uses the regular slope and Taylor estimates along the lower graph. |
| Items 6.30, 7.38–7.51 | [LayerJets](../Hilbert16/Flags/LayerJets.lean), [ResponseRoot](../Hilbert16/Flags/ResponseRoot.lean), [ResponseRestore](../Hilbert16/Flags/ResponseRestore.lean) | Passes local holomorphic approximations through implicit equations with subexponential inverse Jacobian bounds, controlling the real derivatives and Cauchy–Riemann errors. |
| §§6–7 | [SeamReadiness](../Hilbert16/Flags/SeamReadiness.lean), [RawTriple](../Hilbert16/Flags/Intrinsic/RawTriple.lean), [SourceTriple](../Hilbert16/Flags/Variations/SourceTriple.lean) | Puts moving samples, individual forward rays and families on one fixed ray into a common description with independent inputs. |
| §§6–7 | [JointAccuracy](../Hilbert16/Flags/JointAccuracy.lean), [JointGaps](../Hilbert16/Flags/JointGaps.lean), [RestoredData](../Hilbert16/Flags/Variations/RestoredData.lean) | Compares solutions of the regular equations at consecutive levels and controls their derivatives on the complex bands. |
| §§6–7 | [ForwardLimits](../Hilbert16/Flags/Intrinsic/ForwardLimits.lean), [ObservedLimit](../Hilbert16/Flags/Variations/ObservedLimit.lean), [RecordControls](../Hilbert16/Flags/Intrinsic/RecordControls.lean) | Recovers central values and excludes negative orders on the additional observations at the ends of a transition. |
| §§7.8–7.10 | [ReadyThread](../Hilbert16/Flags/Variations/ReadyThread.lean), [ThreadDerivative](../Hilbert16/Flags/Variations/ThreadDerivative.lean), [ThreadCarry](../Hilbert16/Flags/Variations/ThreadCarry.lean) | Differentiates all orders in one ordinary direction at intermediate tests and carries the expansion to the smaller family. |
| §§7.8–7.11 | [ProfileSaved](../Hilbert16/Flags/ProfileSaved.lean), [NextSights](../Hilbert16/Flags/Intrinsic/NextSights.lean), [LinkViews](../Hilbert16/Flags/LinkViews.lean), [LinkTransport](../Hilbert16/Flags/LinkTransport.lean) | Preserves the implicit slope estimates and the tests at both ends of the transition through successive changes of variables. |
| §§7–8 | [AxisRing](../Hilbert16/Flags/Intrinsic/AxisRing.lean), [AxisOperation](../Hilbert16/Flags/Intrinsic/AxisOperation.lean), [NextGeometry](../Hilbert16/Flags/Intrinsic/NextGeometry.lean), [AxisPulls](../Hilbert16/Flags/Intrinsic/AxisPulls.lean) | Uses analyticity on the real test paths to recover the solution on actual inputs and carry the germ ring to the graph of a regular scalar equation. |
| §§7–8 | [RealizedRecord](../Hilbert16/Flags/Intrinsic/RealizedRecord.lean), [RecordSignal](../Hilbert16/Flags/Intrinsic/RecordSignal.lean), [RecordSolve](../Hilbert16/Flags/Intrinsic/RecordSolve.lean), [Transitions](../Hilbert16/Flags/Intrinsic/Transitions.lean) | Gives the initial tests and derives preservation under a regular scalar solve from the transition property of the successive implicit equations. |

### Elimination on a sequence

| Manuscript | Lean entry points | Scope |
| --- | --- | --- |
| §7.9, §§8.1–8.10 | [Moderate](../Hilbert16/Elimination/Moderate.lean), [Inverse](../Hilbert16/Elimination/Inverse.lean), [Visible](../Hilbert16/Elimination/Visible.lean) | Quantitative inversion and Taylor rescaling preserve a nonzero coefficient of lower order and decrease the directional order of vanishing. |
| Lemmas 8.25–8.26 | [Reverse](../Hilbert16/Reexpansion/Reverse.lean), [Depth](../Hilbert16/Reexpansion/Depth.lean) | Bounds reverse Taylor expansions along moving segments. One finite depth suffices for any fixed finite list of tolerances. |
| Items 8.5, 8.26–8.32 | [Records](../Hilbert16/Reexpansion/Records.lean), [Shift](../Hilbert16/Reexpansion/Shift.lean), [Condition](../Hilbert16/Reexpansion/Condition.lean) | Uses Schur complements to control the Jacobian and the derivatives of an implicit change of variables at fixed old outputs. |
| Items 8.77–8.89 | [Squeezing](../Hilbert16/Reexpansion/Squeezing.lean), [TrialLimits](../Hilbert16/Reexpansion/TrialLimits.lean), [Stages](../Hilbert16/Reexpansion/Stages.lean) | Given derivative bounds, independence and expansions in a fixed chart, chooses one approximation depth for promotion or bounded rescaling. |
| Lemmas 8.50, 8.67 | [Global](../Hilbert16/Elimination/Global.lean), [Weights](../Hilbert16/Elimination/Weights.lean), [Ordinary](../Hilbert16/Elimination/Ordinary.lean) | Inverts the logarithmic chart and recovers ordinary derivative limits from pointwise bounds and signed leading expansions. |
| Thm. 8.89, step 5 | [Correction](../Hilbert16/Elimination/Correction.lean), [Slice](../Hilbert16/Elimination/Slice.lean), [RegularField](../Hilbert16/Elimination/RegularField.lean) | Corrects the input sequence for one forward map. Local comparison on slices gives the derivative limits used in descent. |
| Items 8.77, 8.89 | [Modes](../Hilbert16/Elimination/Modes.lean), [Steps](../Hilbert16/Elimination/Steps.lean), [Tolerance](../Hilbert16/Elimination/Tolerance.lean), [PowerApprox](../Hilbert16/Elimination/PowerApprox.lean) | Proves a joint induction for visible terms and negligible terms from the stated hypotheses on elementary steps. Negligible terms require only finitely many decisions at each step. |
| Thm. 8.89 | [Descent](../Hilbert16/Elimination/Descent.lean), [Drop](../Hilbert16/Elimination/Drop.lean), [Directional](../Hilbert16/Elimination/Directional.lean), [Initial](../Hilbert16/Elimination/Initial.lean) | Preserves isolation in the flag chart. The exact case chooses a direction, excludes orders zero and one, and decreases the order after comparison. |
| Items 8.34, 8.57 | [Calibration](../Hilbert16/Insertion/Calibration.lean), [NodeJets](../Hilbert16/Insertion/NodeJets.lean), [DampedJets](../Hilbert16/Insertion/DampedJets.lean) | Keeps the flag on a subsequence after small displacements. Estimates mixed derivatives and errors of monomials relative to their size where required. |
| Items 8.77–8.89 | [PendingInduction](../Hilbert16/Reexpansion/PendingInduction.lean), [GraphInsert](../Hilbert16/Insertion/GraphInsert.lean), [Restriction](../Hilbert16/Insertion/Restriction.lean), [Escape](../Hilbert16/Insertion/Escape.lean) | Inserts a width on either the original flag or a bounded graph over it. The new chart has local uniqueness and at most one additional ordinary coordinate. |
| Thm. 8.89 | [ProductDerivative](../Hilbert16/Insertion/ProductDerivative.lean), [MovingRescale](../Hilbert16/Insertion/MovingRescale.lean) | Uses the width at each individual trial to obtain inverse estimates and decrease multiplicity under the stated approximation hypotheses. |
| Thm. 8.89 | [SignedSolve](../Hilbert16/Insertion/SignedSolve.lean), [ParameterRescaling](../Hilbert16/Insertion/ParameterRescaling.lean), [OneOrdinary](../Hilbert16/Insertion/OneOrdinary.lean), [Recursive](../Hilbert16/Insertion/Recursive.lean) | Handles simple changes of scale, inverse bounds and the one-variable case. [Recursive elimination](../Hilbert16/Insertion/First/Reopening.lean) treats all dimensions under the graph rules. |
| §§7–8 | [CoverRing](../Hilbert16/Flags/CoverRing.lean), [StationaryRules](../Hilbert16/Flags/StationaryRules.lean), [LinkedSlope](../Hilbert16/Flags/LinkedSlope.lean) | Controls mixed derivatives on enlarged charts and proves graph rules for fixed backgrounds. |
| Items 8.25–8.34 | [RebuildError](../Hilbert16/Insertion/RebuildError.lean), [FractionRebuild](../Hilbert16/Insertion/FractionRebuild.lean), [SlotTower](../Hilbert16/Insertion/SlotTower.lean) | Reconstructs derivatives at the centre and visible divisors. Inserting several independent widths preserves the old monomials and projected points. |
| Thm. 8.89 | [Nonunit](../Hilbert16/Insertion/Nonunit.lean) | Handles a vanishing first centre coefficient when the ratio of its monomial root to the transverse displacement stays bounded. |
| Items 8.25–8.89 | [Program](../Hilbert16/Insertion/Program.lean), [ProgramRecursive](../Hilbert16/Insertion/ProgramRecursive.lean), [SquareImage](../Hilbert16/Insertion/SquareImage.lean) | Records formulas, parameters, inserted widths and regular solves. A visible lower-dimensional result is expressed by simultaneous equations with a controlled inverse. |
| Lemmas 8.25, 8.67 | [SurfaceCorrect](../Hilbert16/Insertion/SurfaceCorrect.lean), [ContactOrder](../Hilbert16/Insertion/ContactOrder.lean) | Corrects perturbed equations while fixing the calling coordinates. Directional estimates along the sequence imply ordinary derivative limits on product neighbourhoods. |
| Items 8.25–8.89 | [PlacementFormula](../Hilbert16/Insertion/PlacementFormula.lean), [DepthRate](../Hilbert16/Insertion/DepthRate.lean), [RebuiltUnit](../Hilbert16/Insertion/RebuiltUnit.lean), [SolveJets](../Hilbert16/Insertion/SolveJets.lean) | Controls the Taylor remainder when the pivot derivatives decay with the width, after division by a visible weight and through a regular solve. |
| Thm. 8.89 | [JetTest.Absolute](../Hilbert16/Insertion/JetTest/Absolute.lean) | Shows that the divided function has lower directional multiplicity or becomes a regular factor, given estimates on the width and coefficients. |
| §§8.15–8.16 | [StackRun](../Hilbert16/Insertion/StackRun.lean), [AdjustedCoefficients](../Hilbert16/Insertion/AdjustedCoefficients.lean), [Close](../Hilbert16/Insertion/Plan/Close.lean), [Reopening](../Hilbert16/Insertion/First/Reopening.lean) | Compares the normalized Taylor coefficients after successive solves. When terms are negligible, retains a subsystem and controls the remaining rows by bounded parameters. |

### Model passages

| Manuscript | Lean entry points | Scope |
| --- | --- | --- |
| §9 | [Transfer](../Hilbert16/Transfer.lean) | Realizes Gevrey coefficients by smooth functions and gives one-rate transition estimates from the layer estimates. Convergent expressions have uniform expansions on moving bands. |
| §9 | [Slow.Solution](../Hilbert16/Transfer/Slow/Solution.lean) | Constructs a jointly holomorphic stable solution and endpoint with an explicit two-index error on a domain of small inputs. |
| §§9–11 | [Layer.Germ](../Hilbert16/Transfer/Layer/Germ.lean), [Slow.Germ](../Hilbert16/Transfer/Slow/Germ.lean), [ModelFamily](../Hilbert16/Flags/ModelFamily.lean), [Comparable](../Hilbert16/Transfer/Comparable/Certified.lean) | Derives regular and stable one-rate estimates from analytic germs. For comparable rates, ratio monomials and a slower or bounded mismatch give joint expansions. |
| §§10–11 | [Slopes](../Hilbert16/Transfer/Slopes/Row.lean), [Annular patch](../Hilbert16/Transfer/Annular/Patch.lean) | Extracts coefficients at small slopes and removes inverse-height losses near the real axis using a weighted estimate and a disc argument. |
| §§9–11 | [Gevrey.Freeze](../Hilbert16/Transfer/Gevrey/Freeze.lean), [Freezing](../Hilbert16/Flags/Freezing.lean), [Reciprocal](../Hilbert16/Transfer/Freeze/Reciprocal.lean) | Freezes the cutoff to obtain a holomorphic approximation with exponentially small derivative errors. Near poles the estimates allow a loss depending on imaginary height. |
| §§9–11, 13 | [LinkSupply](../Hilbert16/Interior/LinkSupply.lean), [Rapid](../Hilbert16/Interior/Rapid.lean), [Root expansion](../Hilbert16/Transfer/Root/Expansion.lean) | Treats regular, damped and two-clock transfers, bounded relative action in the additive models, and sectorial endpoint estimates for the first additive model. |
| §§9–11, 13 | [SectorSupply](../Hilbert16/Interior/SectorSupply.lean), [SectorBeyondG](../Hilbert16/Interior/SectorBeyondG.lean), [SectorBeyondH](../Hilbert16/Interior/SectorBeyondH.lean) | Treats unbounded relative action in both additive models. Recovers the real trajectories and represents derivatives in all independent arguments. |

### Subdivision, cyclic matching and final assembly

| Manuscript | Lean entry points | Scope |
| --- | --- | --- |
| §12 | [PoleSubdivision](../Hilbert16/Interior/PoleSubdivision.lean) | Subdivides the unit square with uniform bounds on transverse and tangent pieces. Box and annulus labels retain a consistent choice of roots. |
| Items 12.14–12.20 | [BaseFinite](../Hilbert16/Interior/BaseFinite.lean), [PolePreparation](../Hilbert16/Interior/PolePreparation.lean) | Prepares algebraic root relations, tracks roots over intervals and identifies candidate pole centres. |
| Lemma 12.34 | [Noetherian](../Hilbert16/Interior/Noetherian.lean), [RankIncrease](../Hilbert16/Interior/RankIncrease.lean), [ThinData.stratification](../Hilbert16/Interior/PlaneStrata.lean) | Uses Weierstrass division, Noetherian local rings and rank tests to cover thin planar images by a bounded number of points, tangent pieces and transverse pieces. |
| Items 12.34–12.36 | [ProjectedEdges](../Hilbert16/Interior/ProjectedEdges.lean), [Partition](../Hilbert16/Interior/Partition.lean) | Builds uniform subdivisions from finitely many pieces with compact analytic descriptions. A partition with valid terminal charts gives an atlas. |
| §§12–13 | [SceneClassification](../Hilbert16/Interior/SceneClassification.lean), [SceneSimple](../Hilbert16/Interior/SceneSimple.lean) | Classifies stationary regions and simple limiting roots. [The remaining annular cases](../Hilbert16/Interior/SceneFinal.lean) are handled by changing the weights at a rational resonance. |
| §§12–13 | [Geometry](../Hilbert16/Geometry.lean), [Connectors](../Hilbert16/Connectors.lean), [Assembly](../Hilbert16/Assembly.lean) | Cuts orbits into bounded words, constructs short connectors and assembles cyclic matching systems. Includes a uniform allowance for exceptional orbits. |
| §§13.1–13.2 | [Interior](../Hilbert16/Interior.lean) | Constructs analytic real transfers for damped, additive, annular and two-clock equations with integrable majorants. |
| §§13–14 | [Sheet](../Hilbert16/Continuation/Sheet.lean), [Release](../Hilbert16/Continuation/Release.lean) | Represents implicit derivatives by polynomial expressions using independent inverse-Jacobian coordinates. The lift preserves isolation. |
| §§13.9–14.7 | [Rank](../Hilbert16/Rank.lean), [Separation](../Hilbert16/Separation.lean), [Targets](../Hilbert16/Targets.lean) | Uses the derivative of the return map to give rank at represented solutions and separation in each regular minor chart. |
| §§14.1 and 14.7 | [Path](../Hilbert16/Continuation/Path.lean), [Reduction](../Hilbert16/Continuation/Reduction.lean) | Preserves isolation through a locally unique lift. Treats convergent effective arguments and provides a separate path criterion for escaping arguments. |
| §§13–14 | [Source](../Hilbert16/Flags/Intrinsic/Source.lean), [BridgeElimination](../Hilbert16/Interior/BridgeElimination.lean), [Initial](../Hilbert16/Flags/Intrinsic/Initial.lean) | Connects independent transfer derivatives to elimination of the derived equations at their actual arguments. |
| §14.7 | [Main](../Hilbert16/Main.lean), [RegistryBound](../Hilbert16/Flags/Intrinsic/RegistryBound.lean), [Matching](../Hilbert16/Matching.lean) | Assembles the registry and the degree-uniform bound. |

## Changes of argument and external dependencies

The proof follows the manuscript’s strategy. Several arguments and intermediate statements have been adapted.

- **Counting.** The induction uses one regular tilt for a countable set of parameter values. Ordered column selections may count a minor more than once in the sum defining the bound. They still form a finite family.
- **Finite effective arguments.** The proof uses [analytic preparation](../Hilbert16/Weierstrass.lean), [compactification of polynomial coordinates](../Hilbert16/Compactify.lean), [Rolle’s theorem](../Hilbert16/Rolle.lean) and [small sublevel sets](../Hilbert16/SmallSublevels.lean). This avoids an appeal to o-minimality of the real field with restricted analytic functions and exponentiation. The planar subdivision likewise uses [compact analytic descriptions and rank tests](../Hilbert16/Interior/PlaneStrata.lean).
- **Complex estimates.** An absolute constant in the bound for the Cauchy transform suffices. Stable transfers use a bounded Fourier inverse and explicit integration of resonant coefficients. The analytic germs on the two sides of the complex band are tracked separately. Agreement where needed on the real axis follows from the test estimates.
- **Higher derivatives.** The domain where an error estimate holds can vary with the level of the expansion. Near a possible pole, the estimates also depend on the imaginary height. The [angular estimates](../Hilbert16/Flags/Variations/Allowance.lean) remain valid when the individual exponential rates differ. The proof can therefore combine estimates for families of rays and reuse them after another implicit solve.
- **Elimination.** The induction works directly with isolation and an ordinary direction of finite order. The order in the new transverse direction decreases after bounded rescaling. To obtain limits of derivatives, the proof subtracts analytic germs and applies the real mean value theorem one direction at a time. In the regular case, the width is evaluated at the displaced point and compared with its value at the centre. For a finite list of required accuracies, the proof chooses one Taylor depth before passing to sufficiently late points of the sequence.

The bundled Dulac modules provide the [orbit definitions](../Dulac/Trajectory.lean) and results about [flows](../Dulac/Flow/GermFlow.lean), [transverse crossings](../Dulac/Dynamics/PlanarCrossing.lean), [compactification](../Dulac/Geometry/Compactification.lean) and [variation of periodic orbits](../Dulac/Periodic/Variation.lean). The degree-uniform bound is independent of the fixed-field finiteness theorem and the quadratic bound. [`TheoremA.dulac`](../Hilbert16/Statement.lean) derives fixed-field finiteness as a corollary.

## Verification

See the [README](../README.md) for the build and [audit](../scripts/Audit.lean) commands and the [verification record](Verification.md) for the checks performed. The checks concern the stated Lean theorems and their proofs. The manuscript references are a guide to the adapted argument.
