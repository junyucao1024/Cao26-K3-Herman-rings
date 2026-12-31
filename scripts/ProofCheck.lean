module

import Lean
import Lake.Check.Util

/-!
# Audit the proof terms

Traverse the dependencies of each K3 result with Lake.Check.Util.
Check the analytic and geometric steps used by the proof and reject
any excluded declarations in the transitive closure.
-/

open Lean

namespace ProofCheck

-- Each call still builds its own transitive closure. Cache only direct
-- edges, after rejecting unknown declarations and extra axioms. The cache
-- belongs to one immutable environment and is discarded after this run.
private abbrev Edges := IO.Ref (Std.HashMap Name (List Name))

private def dependencies (edges : Edges) (env : Environment) (root : Name) :
    IO (Std.HashSet Name) := do
  let mut graph ← edges.swap {}
  let mut todo := [root]
  let mut seen : Std.HashSet Name := {}
  while let n :: names := todo do
    todo := names
    if seen.contains n then continue
    seen := seen.insert n
    if let some children := graph[n]? then
      todo := children ++ todo
      continue
    let some info := env.find? n | throw <| IO.userError s!"Unknown declaration {n}"
    if let .axiomInfo _ := info then
      unless [`propext, `Quot.sound, `Classical.choice].contains n do
        throw <| IO.userError s!"Unexpected axiom {n} in {root}"
    let (_, children) := (Lake.Check.runForUsedConsts (m := StateM (List Name)) info
      fun dependency => modify (dependency :: ·)).run []
    graph := graph.insert n children
    todo := children ++ todo
  edges.set graph
  return seen

private def audit (edges : Edges) (env : Environment) (root : Name) (required : List Name)
    (excluded : List Name := []) : IO Unit := do
  let seen ← dependencies edges env root
  let missing := required.filter fun n => !seen.contains n
  unless missing.isEmpty do throw <| IO.userError s!"{root} does not use {missing}"
  for n in excluded do
    unless (env.find? n).isSome do throw <| IO.userError s!"Unrecognized exclusion {n}"
    if seen.contains n then throw <| IO.userError s!"{root} uses {n}"
  IO.println s!"{root} uses {seen.size} declarations. All checks passed."
  (← IO.getStdout).flush

def verify (env : Environment) : IO Unit := do
  let edges : Edges ← IO.mkRef {}
  audit edges env `K3HermanRings.Projective.lineHausdorff
    []
  audit edges env `K3HermanRings.Projective.lineSecondCountable
    []
  audit edges env `K3HermanRings.Projective.lineCompact
    []
  audit edges env `K3HermanRings.Paper.detector
    [`K3HermanRings.Elimination.exact_detector,
     `K3HermanRings.Triple.good_iff,
     `K3HermanRings.Triple.no_critical,
     `K3HermanRings.Triple.no_rank_zero]
  audit edges env `K3HermanRings.Paper.double_cover
    [`K3HermanRings.Cover.OpenData.finite_free,
     `K3HermanRings.Cover.open_cover,
     `K3HermanRings.Cover.Block.Patch.dehom_iff,
     `K3HermanRings.Cover.OpenData.equations]
  audit edges env `K3HermanRings.Paper.nonsingular
    [`K3HermanRings.Geometry.Frame.full_rank,
     `K3HermanRings.Geometry.two_columns]
  audit edges env `K3HermanRings.Paper.irregularity
    [`K3HermanRings.Algebraic.h1_structure,
     `K3HermanRings.Double.h1_zero,
     `K3HermanRings.Cech.Affine.split_cover,
     `K3HermanRings.Double.obstruction]
  audit edges env `K3HermanRings.Paper.k3
    [`K3HermanRings.Geometry.atlas,
     `K3HermanRings.Geometry.connected,
     `K3HermanRings.Residue.TwoForm.scalar,
     `K3HermanRings.Residue.nonvanishing,
     `K3HermanRings.Paper.irregularity]
  audit edges env `K3HermanRings.Paper.picard_bound
    [`K3HermanRings.Picard.independent,
     `K3HermanRings.Intersection.exact_zero,
     `K3HermanRings.Lattice.intersection]
  audit edges env `K3HermanRings.Paper.family
    [`K3HermanRings.Paper.pair,
     `K3HermanRings.Picard.column,
     `K3HermanRings.Residue.TwoForm.signs,
     `K3HermanRings.complex_entropy,
     `K3HermanRings.Wedge.exists_product,
     `K3HermanRings.Green.Test.weak]
  audit edges env `K3HermanRings.Paper.singular_dynamics
    [`K3HermanRings.Central.singular,
     `K3HermanRings.Central.rotation,
     `K3HermanRings.Central.atX]
  audit edges env `K3HermanRings.Paper.persistence
    [`K3HermanRings.Smoothing.persistence,
     `K3HermanRings.Smoothing.isotopy,
     `K3HermanRings.Smoothing.graph,
     `K3HermanRings.Smoothing.analytic_right,
     `K3HermanRings.Smoothing.regular_near,
     `K3HermanRings.Smoothing.analytic_iterate]
  audit edges env `K3HermanRings.Smoothing.good_direction
    [`K3HermanRings.Penteract.uniform_pencil,
     `K3HermanRings.Penteract.first_term,
     `K3HermanRings.Model.central_singular]
  audit edges env `K3HermanRings.Paper.normal_form
    [`K3HermanRings.Herman.counter_lipschitz,
     `K3HermanRings.Herman.Input.solve,
     `K3HermanRings.Herman.counter_rotation]
  audit edges env `K3HermanRings.Paper.adjust
    [`K3HermanRings.Herman.select,
     `K3HermanRings.Herman.counter_continuous,
     `K3HermanRings.zero_persistence,
     `K3HermanRings.Herman.counter_is_shift]
  audit edges env `K3HermanRings.Paper.dense_angles
    [`K3HermanRings.choose_DC,
     `K3HermanRings.torusDC_ae]
  audit edges env `K3HermanRings.Paper.prescribed_rotation
    [`K3HermanRings.Smoothing.prescribed_rotation,
     `K3HermanRings.Graph.prescribed,
     `K3HermanRings.Herman.select,
     `K3HermanRings.Model.good_pencil,
     `K3HermanRings.Paper.realize]
    [`K3HermanRings.Paper.real_main]
  audit edges env `K3HermanRings.Paper.real_main
    [`K3HermanRings.constructed,
     `K3HermanRings.Graph.smoothings,
     `K3HermanRings.Paper.realize,
     `K3HermanRings.Paper.complex_dynamics,
     `K3HermanRings.Paper.pair,
     `K3HermanRings.Realization.distinct_components,
     `K3HermanRings.Realization.canonical_volume,
     `K3HermanRings.Realization.support,
     `K3HermanRings.Wedge.Product.away,
     `K3HermanRings.Realization.real_action_entropy]
    [`K3HermanRings.Lattice.full_charpoly]
  audit edges env `K3HermanRings.Paper.complex_main
    [`K3HermanRings.constructed,
     `K3HermanRings.Graph.selected,
     `K3HermanRings.Herman.select,
     `K3HermanRings.Graph.Selected.j₀_chart,
     `K3HermanRings.complex_entropy,
     `K3HermanRings.Linearizes.in_fatou]
    [`K3HermanRings.Realization.distinct_components,
     `K3HermanRings.Wedge.exists_product,
     `K3HermanRings.Paper.real_main]
  audit edges env `K3HermanRings.Elimination.exact_detector
    [`K3HermanRings.Elimination.neighborhood,
     `K3HermanRings.Elimination.eliminate,
     `K3HermanRings.Penteract.exists_good]
  audit edges env `K3HermanRings.Triple.good_iff
    [`K3HermanRings.Triple.smooth_three,
     `K3HermanRings.Triple.no_rank_zero]
  audit edges env `K3HermanRings.Triple.homeo
    [`K3HermanRings.Triple.forget]
  audit edges env `K3HermanRings.Segre.image
    [`K3HermanRings.Segre.reconstruct]
  audit edges env `K3HermanRings.Segre.closed_embedding
    [`K3HermanRings.Segre.embed_injective]
  audit edges env `K3HermanRings.Cover.OpenData.evaluates
    [`K3HermanRings.Cover.Block.Patch.evaluation]
  audit edges env `K3HermanRings.Cover.OpenData.solutions
    [`K3HermanRings.Cover.Block.Patch.homogeneous_iff]
  audit edges env `K3HermanRings.Cover.trace_properties
    []
  audit edges env `K3HermanRings.Cover.trace_base_change
    []
  audit edges env `K3HermanRings.Cover.quadratic_base_change
    []
  audit edges env `K3HermanRings.Cover.Coordinate.exchange_eq_trace
    [`K3HermanRings.Cover.Coordinate.toRoot_flip]
  audit edges env `K3HermanRings.Cover.Coordinate.ramification
    []
  audit edges env `K3HermanRings.Deck.T_regular
    [`K3HermanRings.Deck.A_regular,
     `K3HermanRings.Deck.B_regular]
  audit edges env `K3HermanRings.Geometry.PairFrame.smooth_branch
    [`K3HermanRings.Geometry.no_annihilator,
     `K3HermanRings.Cover.pencil_proper]
  audit edges env `K3HermanRings.Algebraic.adjunction
    [`K3HermanRings.Residue.formula,
     `K3HermanRings.Algebraic.det_polynomial]
  audit edges env `K3HermanRings.Residue.TwoForm.signs
    [`K3HermanRings.Residue.A_sign,
     `K3HermanRings.Residue.B_sign,
     `K3HermanRings.Residue.TwoForm.scalar]
  audit edges env `K3HermanRings.Picard.Line.Iso.class_eq
    [`K3HermanRings.Picard.Line.Iso.logNorm_cd]
  audit edges env `K3HermanRings.Picard.rank
    [`K3HermanRings.Picard.independent_classes,
     `K3HermanRings.Picard.class_bundle,
     `K3HermanRings.Picard.Line.exists_metric]
  audit edges env `K3HermanRings.Picard.independent_integral
    [`K3HermanRings.Picard.independent_classes]
  audit edges env `K3HermanRings.Picard.column
    [`K3HermanRings.Picard.column_A,
     `K3HermanRings.Picard.column_B,
     `K3HermanRings.Lattice.multiply]
  audit edges env `K3HermanRings.Lattice.degree_formula
    [`K3HermanRings.Lattice.degree_step]
  audit edges env `K3HermanRings.spectral_entropy
    [`K3HermanRings.complex_entropy,
     `K3HermanRings.Lattice.radius]
  audit edges env `K3HermanRings.complex_entropy
    [`K3HermanRings.Orbit.entropy_upper,
     `K3HermanRings.Slicing.entropy_lower,
     `K3HermanRings.Lattice.degree_formula]
    [`K3HermanRings.Wedge.exists_product,
     `K3HermanRings.Lattice.full_charpoly]
  audit edges env `K3HermanRings.Orbit.entropy_upper
    [`K3HermanRings.Monotonicity.Patch.mass,
     `K3HermanRings.Orbit.uniform_mass,
     `K3HermanRings.Lattice.graph_mass]
  audit edges env `K3HermanRings.Slicing.entropy_lower
    [`K3HermanRings.Reparam.Block.energy,
     `K3HermanRings.Slicing.bowen_mass,
     `K3HermanRings.Slicing.degree_cover]
  audit edges env `K3HermanRings.Reparam.Block.energy
    [`K3HermanRings.Reparam.polynomial_disks,
     `K3HermanRings.Reparam.one_polynomial]
  audit edges env `K3HermanRings.Graph.prescribed
    [`K3HermanRings.Graph.Family.prepare,
     `K3HermanRings.Herman.select,
     `K3HermanRings.Graph.near_balls]
  audit edges env `K3HermanRings.Herman.cohomology
    [`K3HermanRings.DC.multiplier_le,
     `KAM.eq_fourierSumVec_torusCoeffW,
     `KAM.differentiableOn_fourierSumVec,
     `KAM.norm_fourierSumVec_le]
  audit edges env `K3HermanRings.Herman.Input.solve
    [`K3HermanRings.Herman.Input.normal_form,
     `K3HermanRings.Herman.Input.iterate,
     `K3HermanRings.Herman.Iteration.limit]
  audit edges env `K3HermanRings.Herman.Iteration.limit
    [`KAM.Apost.tendstoUniformlyOn_telescope]
  audit edges env `K3HermanRings.Herman.Approx.next
    [`K3HermanRings.Herman.solve_linear,
     `K3HermanRings.Herman.cohomology]
  audit edges env `K3HermanRings.Herman.counter_lipschitz
    [`K3HermanRings.Herman.compare_counterterms,
     `K3HermanRings.Herman.drift]
  audit edges env `K3HermanRings.zero_persistence
    [`K3HermanRings.fixed_persistence]
  audit edges env `K3HermanRings.Graph.Selected.j₀_chart
    [`K3HermanRings.Graph.Selected.j₀_hol,
     `K3HermanRings.Graph.Selected.j₀_inverse,
     `K3HermanRings.Herman.Solution.local_equiv]
  audit edges env `K3HermanRings.Smoothing.deck_return
    [`K3HermanRings.Deck.A_flips,
     `K3HermanRings.Deck.B_flips]
  audit edges env `K3HermanRings.Smoothing.perturb
    [`K3HermanRings.Smoothing.cpx_diff]
  audit edges env `K3HermanRings.Realization.all_components
    [`K3HermanRings.Realization.component₀,
     `K3HermanRings.Realization.component₁]
  audit edges env `K3HermanRings.Realization.real_action_entropy
    [`K3HermanRings.restricted_entropy_zero]
  audit edges env `K3HermanRings.Realization.distinct_components
    [`K3HermanRings.Rotation.distinct,
     `K3HermanRings.Rotation.constant_on_domain,
     `K3HermanRings.Residue.A_sign,
     `K3HermanRings.Rotation.Action.contraction]
  audit edges env `K3HermanRings.Rotation.torus_closure
    [`K3HermanRings.Rotation.compact_open,
     `K3HermanRings.Rotation.faithful]
  audit edges env `K3HermanRings.Rotation.recurrent
    [`K3HermanRings.DC.cluster]
  audit edges env `K3HermanRings.Rotation.Action.field_analytic
    [`K3HermanRings.Rotation.LocalFlow.generator_analytic]
  audit edges env `K3HermanRings.Rotation.Limit.volume
    [`K3HermanRings.Rotation.limit_derivative]
  audit edges env `K3HermanRings.Realization.swap_components
    [`K3HermanRings.Deck.A_component]
  audit edges env `K3HermanRings.Realization.coupled_reverse
    [`K3HermanRings.Deck.power_reverse]
  audit edges env `K3HermanRings.Volume.independent
    [`K3HermanRings.Volume.induced_iff]
  audit edges env `K3HermanRings.Volume.prob_invariant
    [`K3HermanRings.Volume.invariant]
  audit edges env `K3HermanRings.Realization.canonical_volume
    [`K3HermanRings.Realization.not_ergodic,
     `K3HermanRings.Volume.deck_invariant]
  audit edges env `K3HermanRings.Green.Test.weak
    [`K3HermanRings.Green.Test.integral_potential,
     `K3HermanRings.Green.potential_limit]
  audit edges env `K3HermanRings.Green.Test.vanishes
    [`K3HermanRings.Green.density_bound,
     `K3HermanRings.Green.Test.weak]
  audit edges env `K3HermanRings.Green.uniform_zero
    [`K3HermanRings.Green.compact_slope]
  audit edges env `K3HermanRings.Wedge.joint
    [`K3HermanRings.Green.dual_swap,
     `K3HermanRings.Wedge.tail]
  audit edges env `K3HermanRings.Wedge.exists_product
    [`K3HermanRings.Wedge.diagonal,
     `K3HermanRings.Wedge.joint,
     `K3HermanRings.Maximal.Limits.maximizes]
  audit edges env `K3HermanRings.Wedge.Product.unique
    []
  audit edges env `K3HermanRings.Wedge.Product.away
    [`K3HermanRings.Wedge.compact_zero,
     `K3HermanRings.Wedge.uniform_bound]
    [`K3HermanRings.maximizing_disjoint,
     `K3HermanRings.maximal_support]
  audit edges env `K3HermanRings.Maximal.exists_maximizer
    [`K3HermanRings.Maximal.small_balls,
     `K3HermanRings.Maximal.Limits.maximizes]
    [`K3HermanRings.Wedge.exists_product]
  audit edges env `K3HermanRings.maximizing_disjoint
    [`K3HermanRings.maximal_support,
     `K3HermanRings.compact_null,
     `K3HermanRings.maximizing_components]
    [`K3HermanRings.Wedge.Product.away]
  audit edges env `K3HermanRings.Realization.support
    [`K3HermanRings.maximizing_disjoint,
     `K3HermanRings.Realization.canonical_volume]
    [`K3HermanRings.Wedge.Product.away]
  audit edges env `K3HermanRings.Triple.inverse
    [`K3HermanRings.Triple.homeo,
     `K3HermanRings.Triple.kernel_cut]
  audit edges env `K3HermanRings.Cover.trace_flip
    []
  audit edges env `K3HermanRings.Smoothing.regular_near
    [`K3HermanRings.Central.transverse_graph]
  audit edges env `K3HermanRings.Geometry.connected
    [`K3HermanRings.Geometry.clopen_image,
     `K3HermanRings.Geometry.clopen_fixed]
  audit edges env `K3HermanRings.Rotation.distinct
    [`K3HermanRings.Rotation.Limit.volume,
     `K3HermanRings.Rotation.Action.field_analytic,
     `K3HermanRings.Rotation.constant_on_domain]
  audit edges env `K3HermanRings.Green.Test.positive
    [`K3HermanRings.Green.Test.weak]
  audit edges env `K3HermanRings.Green.decomposition
    [`K3HermanRings.Green.potential_step]
  audit edges env `K3HermanRings.Wedge.Product.maximal
    [`K3HermanRings.Wedge.Product.unique,
     `K3HermanRings.Wedge.exists_product]
  audit edges env `K3HermanRings.Rotation.Limit.unique
    []
  audit edges env `K3HermanRings.Lattice.full_charpoly
    [`K3HermanRings.Lattice.opposite_on_ker,
     `K3HermanRings.Lattice.gram_kernel,
     `K3HermanRings.Lattice.intersection,
     `K3HermanRings.Lattice.multiply,
     `K3HermanRings.Lattice.charpoly_T]
    [`K3HermanRings.complex_entropy]
  audit edges env `K3HermanRings.deck_fatou_eq_forward
    [`K3HermanRings.Volume.deck_invariant,
     `K3HermanRings.fatou_eq_forward,
     `K3HermanRings.forward_recurrence]

end ProofCheck

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Solution }] {} (level := .private)
  ProofCheck.verify env
