# Uniform equilibrium payoffs in Lean

**Claim (a).** Both existence statements have proofs in this project. For every finite stochastic game with nonempty action sets there exists one array of payoffs indexed by starting state and player. For each positive tolerance there is one behavior profile and one positive threshold that work for every sufficiently large horizon, every starting state, every player and every unilateral behavior strategy.

The [five-page guide](guide/ProofGuide.pdf) explains the definitions and proofs and works out the three-player example. The two proof endpoints are [SG.Game.uniform](GameTheory/Uniform.lean) and [SG.Quitting.uniform](GameTheory/Quitting.lean). The following table gives the equivalent statements in terms of finite trajectories, as well as additional results.

Open [ProofBrowser.html](ProofBrowser.html) locally to read the files without installing Lean. Select a proof, search for a declaration or use the reading list. The theorem links follow references in the actual proof terms. A [plain text report](ProofTerms.txt) lists selected paths.

| What to inspect | Lean theorem | Where to start |
|---|---|---|
| General result, explicit probabilities and quantifiers | `PublicGame.uniform` | [General](GameTheory/Specification/General.lean) |
| One live state, a unique safe profile | `PublicGame.OneLive.uniform` | [OneLive](GameTheory/Specification/OneLive.lean) |
| Ordinary quitting, including payment on the quitting move | `PublicGame.Quitting.uniform`, `PublicGame.Quitting.immediate` | [Quitting](GameTheory/Specification/Quitting.lean) |
| Equality of the two payoff calculations, at each target | `PublicGame.same_payoff` | [Bridge](GameTheory/Specification/Bridge.lean) |
| History specified by two time-indexed arrays, for n ≥ 3 | `Dated.same_target`, `Dated.general` | [Additional audit](HistoryAudit.lean) |
| Unique law from the conditional probabilities at reachable histories | `Conditional.unique`, `Conditional.same_target` | [Conditional laws](ConditionalAudit.lean) |
| Finite-data alternative with explicit lists and bounded plans | `SG.Game.finite_alternative` | [Alternative](GameTheory/Paper/Alternative.lean) |
| A direct cyclic solution and a quantitative obstruction to stationarity | `SG.FTV.payoff`, `SG.FTV.no_stationary_payoff` | [Example](GameTheory/Example/Check.lean) |

The two existence proofs share some mathematical tools. Neither depends on the conclusion of the other. The game-theoretic construction in the short proof uses no multistate argument. [The import report](ProofPaths.txt) lists the shared modules. The development is pinned to Lean 4.19.0 and mathlib v4.19.0.

## Quick start

Install [elan](https://github.com/leanprover/elan) and Git. Run the following in this directory for the first build.

```sh
sh verify.sh --cache
```

The optional `--cache` argument fetches just the mathlib cache needed by the sources. On subsequent runs, use `sh verify.sh`. The script builds the project, prints the statements and axiom dependencies, and runs two replays. For only the build and a short audit run the commands below.

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get $(cat cache-modules.txt)
lake build GameTheory
lake env lean -t 0 Theorems.lean
lake env lean -t 0 SpecificationAudit.lean
```

For the two proofs separately, build `GameTheory.Specification.General` or `GameTheory.Specification.Quitting`. Each can be built without the other. [Verification instructions](Verification.md) cover the independent checker, the import audit, what each report verifies and the limits of the checks. The archives omit toolchains, generated Lean objects and dependency caches.

## How to check the model

1. Read [Model.lean](GameTheory/Specification/Model.lean), which imports a list of mathlib modules only. A rule is a real-valued function of the public history, current state and action. `Allowed` requires a probability distribution at *every* history. A length-k play records every joint action and every successor state, including the last draw. The probability of a play is the product of the independent action probabilities and the transition probabilities at their actual histories. Its average reward is the sum of k stage rewards divided by k.
2. [Split](GameTheory/Specification/Split.lean) separates the first move from the tail. [Probability](GameTheory/Specification/Probability.lean) proves nonnegativity, total mass one and the recursion for the expected sum. [Bridge](GameTheory/Specification/Bridge.lean) proves that packing and unpacking strategies are inverse operations, that updating a player commutes with conversion, and that the finite sum and recursive expected payoffs agree for every profile and deviation. These files import neither existence proof.
3. `PublicGame.same_payoff` holds for every game and every proposed vector. Thus the independent trajectory model and the proof model have exactly the same set of uniform equilibrium payoffs. [SpecificationAudit.txt](SpecificationAudit.txt) prints the input constraints and statements.
4. [HistoryAudit.lean](HistoryAudit.lean) gives a further check. At decision time t, starting from t = 0, it supplies all t + 1 states and t past action profiles in separate arrays. It sums over two sequences, one for chance draws and one for moves, and divides the expected total by k. The history bijection and payoff equivalence are proved in both directions. `Dated.general` uses players `Fin n` with n ≥ 3. The same file checks the independent quitting result. See [HistoryAudit.txt](HistoryAudit.txt).
5. [ConditionalAudit.lean](ConditionalAudit.lean) starts with any family of normalized distributions on prefixes consistent under truncation. Only conditionals with positive denominators are prescribed. At such histories the conditional action law is the product of the players' probabilities. At such moves the conditional draw is given by the transition array. The proof derives the unique distribution by induction, handling zero-mass branches via nonnegativity. The theorem `Conditional.same_target` proves that using every law satisfying these conditions gives the same set of equilibrium payoffs. The result holds after every legal replacement. See [ConditionalAudit.txt](ConditionalAudit.txt).
6. In all formulations a deviator sees the current state and preceding public history. The replacement policy is unrestricted at all histories and is quantified after the horizon. No decision uses any opponent's action at the current stage. The profile can depend on the tolerance, and the target cannot.

## Exact claim for finite stochastic games

Let `I` and `S` be finite player and state types, and let `A i` be a nonempty finite action type for each player. A decidable equality instance for players is available for any finite player type and is used to replace one player's actions. The proof covers arbitrary finite types, so in particular it covers `Fin n` with n at least three. Rewards are real and the transition law is an arbitrary normalized vector of nonnegative real numbers for every state and action profile. The payoff vector can depend on the starting state. It is chosen once for the whole game.

`SG.Game.uniform` has no assumptions on the game beyond this data. The quantifiers in `uniform_explicit` include an arbitrary replacement strategy for the deviating player, including all its off-path behavior. History-dependent play is essential in the proof. No stationary equilibrium claim is made.

## Exact claim for the independent quitting proof

[GameTheory/Quitting.lean](GameTheory/Quitting.lean) proves the following.

* `SG.Absorbing.uniform_single_safe` applies to any finite nonempty set of players, finite action sets which can differ by player, one live state, and any finite set of permanent reward states. Exactly one pure profile stays live with certainty. All other profiles may still have positive survival probability. Stage rewards and permanent rewards are arbitrary real numbers.
* `SG.Quitting.uniform` applies this to the explicit game with Boolean decisions and absorbing states for all nonempty sets of quitters. The terminal reward starts on the following stage. The reward during the decision stage is an arbitrary input, so it can also equal the terminal reward.

[GameTheory/Game.lean](GameTheory/Game.lean) defines the common model. A behavior profile takes the chronological list of previous state and joint-action pairs and the current state. Each player gets a real probability vector. [GameTheory/Law.lean](GameTheory/Law.lean) multiplies these independent probabilities. The next-state law is then averaged separately. The payoff recursion sums the current stage reward and the expected remaining total conditional on the observed move. The deviation replaces one coordinate at every history by a freely specified function of the same history and current state. One payoff vector indexed by starting state is chosen before the tolerance. Only the profile and threshold can depend on the tolerance. The deviation is universally quantified after the horizon.

## Proof map for the short manuscript

| Mathematical step | Lean source |
|---|---|
| Affine normalization, compactness and quantifiers | GameTheory/Game.lean and GameTheory/Quitting.lean |
| Live-state reward and absorption identities | GameTheory/Absorbing/Model.lean |
| Punishment levels, one-step lower bound and rival inequality | GameTheory/Absorbing/Punishment.lean |
| Punishment for every response and safe-forever branch | GameTheory/Absorbing/Stationary.lean |
| Finite plans, cost infimum, Lipschitz estimate and drop | GameTheory/Absorbing/Cost.lean |
| Fixed points, equilibrium inequalities and isolation at positive slack | GameTheory/Nash.lean and GameTheory/Absorbing/OneStage.lean |
| Permitted unilateral pulse including its entire path | GameTheory/Absorbing/Pulse.lean |
| Fixed-point continuation and transfer to a lower component | GameTheory/Continuation.lean and GameTheory/Descent.lean |
| Instantiation and arbitrarily cheap finite plans | GameTheory/Absorbing/Zero.lean |
| Failure assignment, full strategies and uniform bounds | GameTheory/Identification.lean and GameTheory/Absorbing/{Realization,Cutoff}.lean |

## Differences from the manuscript

1. **Fixed-point argument.** Nash's continuous positive-gain map replaces nearest-point projection. Its fixed points are proved to be exactly the profiles satisfying all the one-stage comparison inequalities. The proof only needs to retain a nonempty part. A track splits the graph of fixed points into two closed pieces. It starts with the entire fixed set selected. If the selected part vanished, a continuous function separating the two colors would give a fixed-point-free self-map of the cylinder. Brouwer rules this out. The port of the cubical Brouwer dependency is credited in [FixedPointTheorems/README.md](FixedPointTheorems/README.md). At a transfer, the new track includes the safe branch and all other fixed points having outputs in the smaller component. At the old minimum precisely the safe branch is selected. At the new endpoint it selects exactly the part required for the next step. This proves the needed transfer without formalizing a numerical degree.
2. **Rare failures.** The monitor updates positive weights from conditional probabilities of failure given each player's action. Against a unilateral change the other players' weights keep their means. An inverse-weight term handles the changing player's own action. At failure the highest weight is selected for punishment. The full proof is in the Lean files, including branches with zero prescribed probability.
3. **Cutoff.** The stage tolerance is at most the square of the survival threshold. This makes a coarser reciprocal bound sufficient. Induction on the chain gives an additive constant in total rewards independent of the horizon and of the deviation.
4. **Scope.** The existence theorem permits arbitrary history dependence. The separate example below shows that stationarity can fail.

## Additional checks against the manuscripts

The finite-data alternative in the general proof is also stated in a form exposing the size and meaning of the data. In [Paper/Lists](GameTheory/Paper/Lists.lean) each possible destination indexes one product, with repetitions allowed, giving at most |B| distinct products at any state. [Paper/Stop](GameTheory/Paper/Stop.lean) bounds the depth of a plan and proves that cutting it on first entry to a terminal state preserves both honest and deviation credit. [Paper/Best](GameTheory/Paper/Best.lean) proves that taking successive pure-action maxima computes the supremum over all behavior deviations on that plan, with an attaining public-history reply. [Paper/Alternative](GameTheory/Paper/Alternative.lean) assembles the two alternatives for normalized payoffs. It also proves that with a nonempty state space and no designated terminals the live alternative must hold. See [PaperAudit.txt](PaperAudit.txt).

The cyclic example uses the original reward scale and zero on the stage of transition. Its [explicit table](GameTheory/Example/Check.lean) records the eight cases. The strategy in [Rotation](GameTheory/Example/Rotation.lean) designates players in cyclic order. The designated player quits with probability one half and the others continue. The target starting with player 0 is (1, 2, 1). The honest expected average differs by at most 4/k from the target for positive k. Even at finite horizons all behavior deviations give the deviating player at most their target. [Obstruction](GameTheory/Example/Obstruction.lean) proves that no stationary strategy profile can satisfy the two required inequalities at tolerance 1/48 or less, for any target or threshold. It suffices to require constant probabilities on the live branch. This quantitative argument strengthens the limiting contradiction used in the manuscripts. See [ExampleAudit.txt](ExampleAudit.txt).

## Proof map for the multistate manuscript

[GameTheory/Uniform.lean](GameTheory/Uniform.lean) applies the proved reduction `uniform_of_crossing` to the proved theorem `crossing`. The intermediate implications are modular. `Crossing` and `Continuation` are defined propositions, and no additional hypotheses are passed to `uniform`. The full audit prints the intermediate statements and their axiom dependencies.

The proof rescales to [1/4, 3/4] and inducts on the number of live states. For the hard case, suppose all relevant reductions admit good exit plans but every finite promise tree has cost at least η² at admissible live promises, for some 0 < η < 1/32. The proof constructs a final communication class with exit comparisons and either the restriction inequality in the no-merger case or synchronized sources in the merger case. A common invariant law then meets the payoff inequalities. This resolves the alternative for the induction. The implementation and compactness lemmas recover the original payoff and deviation quantifiers.

| Mathematical step | Lean source |
|---|---|
| Independent-rival discounted equation, fixed stationary responses and continuity | GameTheory/Punishment/Discount.lean |
| Positive expressions for the response values | GameTheory/Punishment/{Polynomial,Eliminate,Raw}.lean |
| A single power curve that works for finitely many response ratios | GameTheory/Punishment/{Dyadic,Ray,Approach,Curve}.lean |
| Existence of the limit, uniform punishment against arbitrary replies, lower bound and comparison under reductions | GameTheory/Punishment/{Limit,Scale,Uniform,Level}.lean |
| Strategy semantics, public plans and the exit branch | GameTheory/General/{Common,Machine,Plan,Exit}.lean |
| Public score tests and all-horizon estimates | GameTheory/General/{Reserve,Control,Monitor}.lean |
| Finite cycles from the invariant law and communicating products | GameTheory/General/{Block,Cycle,Travel,Frequency,Live}.lean |
| First-entry switch, induction on live states and assembly | GameTheory/General/{Glue,Implementation,Reduction}.lean |
| Terminal reductions, stability and limiting call laws | GameTheory/Alternative/{Stability,Cut,PlanLaw,Calls,Lift}.lean |
| Admissible finite trees and their implementation | GameTheory/Tree/{Moment,Promise,Cost,Account,Step,Realize,Small}.lean |
| Rescaling and induction to the positive-cost case | GameTheory/Alternative/{Affine,Induction}.lean |
| Smoothing inequality and the common minimum | GameTheory/Geometry/{Kernel,Smoothing,Transfer,Minimum}.lean |
| Generic perturbation on all box faces and signs at the minimum | GameTheory/Geometry/{Regular,Directions,Face,Generic,Choice,Box}.lean |
| One-stage inequalities, agreement through legal moves | GameTheory/Local/{Stage,Shift,Nash,Agreement}.lean |
| Rare substitutions and the strict exit direction | GameTheory/Local/{Substitute,Departure,Score,Finance,Direction}.lean |
| Communication classes and marked transitions | GameTheory/Local/{Classes,Mark,MarkNear}.lean |
| Signed cubical count and its homotopy law | GameTheory/Index/{Cochain,Closed,Grid,Balance,Normalize,Compact,Homotopy}.lean |
| Counting isolated parts, perturbation and mixed-action spaces | GameTheory/Index/{Part,Rules,Stability,Profile}.lean |
| Staying components, rectangularity and restrictions | GameTheory/Components/{Support,Cell,Box,Rectangle}.lean |
| Price comparisons, lower bounds and isolation | GameTheory/Selection/{Feasible,Gap,Minimum}.lean |
| Departure estimates, including a forced action | GameTheory/Expansion/{Multi,Spikes,Leading,Exit,Gradient}.lean |
| Sequential protection against a rival action | GameTheory/Selection/{Guard,Shortfall}.lean |
| Continuous modified comparisons and convergence | GameTheory/Selection/{Discount,Compare,Parameters,Limit,Candidate}.lean |
| Selection estimates, support, strict deterrence and guards | GameTheory/Selection/{Floor,Forced,Eligible}.lean |
| Local and simultaneous choices, count when at most one player controls the component | GameTheory/Selection/{Choose,Global,Aim,AimCount,One}.lean |
| Restart law, adaptive discount and payoff balance | GameTheory/Occupation/{Chain,Restart,Drift,Adaptive,Balance,Pool}.lean |
| No-merger endgame using a finite weighted inequality | GameTheory/Occupation/{Ranking,Slope,Weights,Rare,Collected}.lean |
| Synchronizing discounts and merger endgame | GameTheory/Occupation/{Source,Synchronize,Merged}.lean |
| Domain graph, support enlargements and bottom components | GameTheory/Graph/{Domain,Enlarge,Bottom,Paths,End}.lean |
| Centered perturbations, critical departures and structure at meetings | GameTheory/Curvature/{Noise,Offer,Actions,Independent,Exposed,Saddle}.lean |
| Negative lines and the two local sides | GameTheory/Levels/{Line,Tangent,Positive,Slide,Well,Contact,Rays,Fork}.lean |
| Alignment, simultaneous sides and separation by a controller coordinate | GameTheory/Levels/{Boxes,Sides,Chord,Slice}.lean |
| Finite stationary levels and local extension of a common closed sublevel piece | GameTheory/Levels/{Finite,Isolate,Spread,Grow}.lean |
| First contact, binding exits and comparison estimates | GameTheory/Frontier/{Floor,First,Compare,Strict,Face}.lean |
| Individual price lists, revaluation and promotion to a lower face | GameTheory/Prices/{Lists,Family,Guards,Reprice,Fresh,Joint,Trim,Book,Near,Rim,Promote}.lean |
| Variation of a controller through all mixtures and the endpoint | GameTheory/Variation/{Mix,Guard,Binding,All}.lean |
| Initial records, history of restrictions and first retained set | GameTheory/Track/{Data,Bottom,Start}.lean |
| Growth and supremum, contact with a floor, advancement to the next meeting | GameTheory/Track/{Accept,Sup,Band,Cut,Advance}.lean |
| Nested induction with a meeting premise and construction of final data | GameTheory/Track/{Induction,Global}.lean |
| Repricing, opposite-side minima, retention of marked transitions and common prices | GameTheory/Meeting/{Move,Peak,Marks,Prices,Site}.lean |
| Fixed-point counts at both ends, stability and the jump across a meeting | GameTheory/Count/{Into,Ends,Moving,Limit,Turn,Equal}.lean |
| Count decomposition and start of the recursive call | GameTheory/Count/{Cells,Recurse}.lean |
| Lifting the returning selection and matching the labels by cardinality | GameTheory/Match/{Lift,Labels}.lean |
| Choice of representative, preservation of comparisons and resumption | GameTheory/Match/{Retention,Sign,Choose,Quotes,Merge}.lean |
| Unconditional uniform equilibrium and expanded statement | GameTheory/Uniform.lean |
| Intermediate continuation assertion and implication for uniform existence | GameTheory/Occupation/Reduction.lean |

**Proof changes.** In the punishment lemma the original proof uses semialgebraic regularity. Here the discount odds and the independent action weights are parameters. Elimination gives the value of each pure stationary response as an average with nonnegative polynomial weights. On a common subsequence, the integer dyadic orders and all pairwise truncated differences of monomial orders are constant or strictly increasing. Differences of two such samples give integer exponents for a power curve. Terms above the leading order have small relative weight at a sufficiently late sample. After cancellation of the leading power the value is Lipschitz in the curve parameter. One curve works simultaneously for every state and stationary response. The discounted Bellman inequalities and a public scalar update then give a total-payoff bound against every behavior reply. There is no stationary restriction on those replies.

The live branch uses deterministic repetitions of long finite blocks with starting frequencies approximating the invariant law. Each run has a travel window. Its cost, including the chance that travel fails, is in the block estimate. The remaining expected payoff in a block supplies the bias for the score test. A reciprocal reserve controls false alarms. For the exit branch the weight argument from the independent proof extends over chance transitions. Both branches have one error constant independent of the horizon and the deviation.

The multistate tree includes terminal promises in the variance allowance. This enlarges the allowed second moments. The realization proof controls this full variance. The tree cost extends to arbitrary promises by taking an infimum of the cost plus the distance to an admissible promise. It is 1-Lipschitz and agrees with the infimum at admissible promises by the gap rule. At the smoothing step the proof gives the terminal penalty and a variance deduction including the terminal outcomes. The kernel is a normalized smooth bump function with common compact support. The proof uses the reflected shift in mathlib's convolution convention.

The tilt proof uses equal-dimensional Sard on a map whose extra coordinates carry the free parameters for fixed coordinates of a face. Requiring one additional vanishing partial makes that map independent of one variable. For value separation the proof uses a countable family of local inverses and Baire category. At a residual parameter two locally continuous value branches that agree there agree on a neighborhood. The derivative of each branch is the corresponding stationary point, so the points coincide. This proves the same simultaneous genericity conclusion needed by the argument, without a measure estimate for the set of ties.

In the exit direction proof the finite sum of squared scores is bounded by the largest absolute supported score times the mean absolute score. The latter is at most twice the departure probability. The largest supported score tends to zero. With positive variance under the fixed conditional departure law, the variation or true-terminal term dominates a positive constant times the departure probability. At zero variance the reached promises are constant and all supported scores are zero.

The general fixed-point counting rules are proved by oriented cubical differences. The coefficient ring `SG.Counts` consists of sequences of real numbers modulo eventual equality on all sufficiently fine grids. The theorem `counts_cast_injective` ensures that natural multiples of one remain distinct. The count of each constant map is one, the count of disjoint parts adds, and counts of relatively open and closed parts of a fixed-point graph are invariant along a homotopy. The count is insensitive to the extension of the part away from the fixed points. We do not assume or prove that it coincides with the classical integer-valued index. In `index_near`, both the candidate and the perturbation parameter may vary jointly.

The small-departure argument is scalar. For any fixed small replacement probability, every sufficiently close product can be obtained by independently mixing the original coordinates with residual distributions supported on the nearby product. This reduces a sign test to finitely many pure substitution lists. The leading nonzero terms of the substitution polynomial give its sign. The forced-action inequality includes an error proportional to the unforced rate.

In the selection proof the small parameter t is the fourth root of the manuscript's parameter, with approximation error at most t⁸. The protection procedure processes each rival action once. Starting with the discounted advantage, it adds a nonnegative multiple of the current comparison with that rival action forced. The multiplier is the protection scale times the negative part of the comparison at the forced candidate. This is a positive multiple of mixing independently, so a nonnegative maximum is preserved. The resulting decrease at the candidate is the scale times the squared shortfall. The changes are uniformly bounded by four times the list length times the scale when that product is at most one. This gives the required limiting guards. An ultrafilter refining t ↓ 0 takes all compact limits together. The global existence of a candidate is proved for every continuous discount rule in the stated range. The specific occupation-dependent rule satisfies this condition and is used in `Bottom.global`.

The one-controller count uses a direct deformation of the gain map to the chosen representative. A fixed point of that deformation does at least as well as switching individually to the target. Near a feasible profile this switch gives nonnegative comparison gain to each player on a lower face. The descent estimate then forces zero departure. Thus the counted part stays isolated throughout. The argument uses the same one-controller hypothesis as the paper.

For the no-merger endgame the proof carries a weighted inequality backwards through each restriction. On every minimal exit from the final class, its departure rate plus a nonnegative weighted sum of original comparison gains is bounded by a constant times the departure rate from the current domain. A bottom-component step uses a finite maximum of ratios. A restriction to maximizers uses a positive lower bound on the losses at discarded states. At the initial domain we add a multiple of the positive part of the common gradient. The resulting weighted inequality holds on the actual nearby products by the substitution estimate. Together with the restart balance it gives an explicit vanishing bound for the ratio of departures to restarts. In the merger case the record `Source` requires synchronized discounts only for controllers. This is sufficient because all other players then have a unique staying action.

The curvature proof uses the strict variance deduction directly. Along any line with a local affine upper bound, averaging the affine function against a centered perturbation leaves the starting value unchanged. Hence every admissible perturbation along that line must vanish on the support. This suffices for all three randomness exclusions. On a line with no such bound at any interior point a strict chord inequality follows by maximizing the difference from an affine function. This gives the controller coordinate test.

The local meeting proof uses only two derivatives. If the second derivative were positive semidefinite on the free face, symmetry and nonsingularity would give positive definiteness there. The strict transverse signs and compactness of the unit sphere then give a constrained local minimum. Thus at a meeting there is a free direction with strictly negative second derivative. From a nearby lower point choose the sign in which the first derivative is nonpositive. A short segment in that direction descends and joins a neighborhood of the corresponding endpoint on the line through the meeting. This proves the required two-sided conclusion. The proof avoids the full Morse coordinate change. The closed sublevel contains finitely many component closures and possibly additional stationary points, which suffices for the local growth step.

For continuation, each ordinary label has one list of prices per player. A coordinate is tracked as low when its floor is attained. The record `Book` keeps the comparisons for all points on a compact piece, the guards on its low coordinates and the cost bounds at every low contact. The pre-merger record `Fresh` retains the restrictions on joint exits and the comparisons under each staying high action that are needed to vary a controller. On a line mixing the representative with an arbitrary product in its one-controller component, the weak comparisons hold on a relatively open and closed subset of the half-open interval. The limit at the endpoint follows by closedness, even if supported actions disappear there. The strict tests and guards are recovered for the whole family.

The proof of `Track.maximum` takes the supremum of the levels where the same price lists and comparisons work. Each point in the open component there belongs to a component at an earlier accepted level, by compactness of the path to that point. Reaching a new floor strictly reduces the number of still untouched coordinates. The other inductions are on numbers of stationary levels strictly below the end level and strictly above the current level. Resuming after a crossing and beginning a recursive call reduce different counts.

At a meeting `Band.move` uses the guards at the given representative to exclude binding for each action separately along continuous paths of prices. This works up to the box boundaries. A margin is still imposed at the common prices for the saddle and the new local minimum. The opposite-side count only needs to be evaluated at states attaining the maximum of the opposite-side minima. At a marked state the fixed transition is deterministic and its successor's opposite component lies within the source component. For an ordinary state the argument uses `index_moving`. The departure term is unchanged across the meeting. The staying term appears only on the opposite side. The proof compares relatively open and closed parts of fixed-point sets, without selecting a continuous path of equilibria.

At a newly discarded state the opposite ray supplies the same nearby price for every such destination. If a previously staying unilateral action now exits, the difference in that coordinate times the probability of this exit determines its comparison. Strict deterrence forces the indicated sign. This proves the retention needed for the sign rule even without using determinism of individual pure successors in this step. Prices for the union of the closures are chosen by minimizing the corresponding coordinate, then the cost. A bottom component is taken again with these new representatives.

The proofs establish both existence theorems. Some intermediate arguments have been replaced as described above. The project does not formalize the search algorithm for algebraic data in Appendix C, every statement about the classical fixed point index, illustrations or bibliographical assertions. The Lean theorems and the manuscript texts have distinct scopes. The latter have not been independently refereed.

The third-party Brouwer sources and their license are included in the project. The quitting theorem imports none of the multistate lemmas.
