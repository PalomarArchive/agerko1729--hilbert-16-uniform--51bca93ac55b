module

public import Hilbert16.Elimination.Limits
public import Hilbert16.Continuation.Path

@[expose] public section

/-!
# A regular coordinate change over escaping parameters

The target is an independent input to an analytic equation.
The new chart contains the original anchors and recovers the
old coordinate exactly by uniqueness.
-/

noncomputable section
open Function Filter Metric Set Topology
namespace Hilbert16.Elimination
variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {l : Filter P} {K : P × E → E} {x : E}

/-- The replacement coordinate w is kept until a centre restriction. -/
def target (K : P × E → E) (q : (P × E) × E) := K (q.1.1,q.2) - q.1.2

structure Coordinate (l : Filter P) (K : P × E → E) (x : E) where
  U : Set (P × E)
  large : U ∈ l ×ˢ 𝓝 (0:E)
  R : ℝ
  pos : 0 < R
  inverse : E →L[ℝ] E
  box : RootBox U (target K) inverse x R
  limit : Tendsto box.root (l ×ˢ 𝓝 0) (𝓝 x)

omit [FiniteDimensional ℝ P] in
theorem coordinate (J : E ≃L[ℝ] E) (ha : ∀ᶠ w in l ×ˢ 𝓝 x, AnalyticAt ℝ K w)
    (hd : Tendsto (ds K) (l ×ˢ 𝓝 x) (𝓝 (J : E →L[ℝ] E)))
    (hz : Tendsto (fun p => K (p,x)) l (𝓝 0)) : Nonempty (Coordinate l K x) := by
  let t := l ×ˢ 𝓝 (0:E)
  let π := fun q : (P × E) × E => (q.1.1,q.2)
  have ht : Tendsto π (t ×ˢ 𝓝 x) (l ×ˢ 𝓝 x) :=
    (tendsto_fst.comp tendsto_fst).prodMk tendsto_snd
  have ht' : ∀ᶠ q in t ×ˢ 𝓝 x, AnalyticAt ℝ (target K) q := by
    filter_upwards [ht.eventually ha] with q hq
    have h₁ : AnalyticAt ℝ (fun q : (P × E) × E => q.1.1) q := analyticAt_fst.comp analyticAt_fst
    have h₂ : AnalyticAt ℝ (fun q : (P × E) × E => q.1.2) q := analyticAt_snd.comp analyticAt_fst
    exact (hq.comp (h₁.prod analyticAt_snd)).sub h₂
  have hd' : Tendsto (ds (target K)) (t ×ˢ 𝓝 x) (𝓝 (J : E →L[ℝ] E)) := by
    refine (hd.comp ht).congr' ?_
    filter_upwards [ht.eventually ha,ht'] with q hq ht'
    obtain ⟨⟨p,w⟩,y⟩ := q
    change ds K (p,y) = ds (target K) ((p,w),y)
    rw [ds_eq hq.differentiableAt,ds_eq ht'.differentiableAt]
    exact (fderiv_sub_const w).symm
  have hz' : Tendsto (fun q => target K (q,x)) t (𝓝 0) := by
    have h₁ : Tendsto (fun q : P × E => K (q.1,x)) t (𝓝 0) := hz.comp tendsto_fst
    have h₂ : Tendsto Prod.snd t (𝓝 (0:E)) := tendsto_snd
    simpa only [target,sub_self] using h₁.sub h₂
  obtain ⟨D,hD,r,hr,B,hB⟩ := exists_rootBox J ht' hd' hz'
  exact ⟨⟨D,hD,r,hr,_,B,hB⟩⟩

namespace Coordinate
variable (C : Coordinate l K x) {p : P} {w y : E}

def restore (q : P × E) := (q.1,C.box.root q)

def centre (p : P) := C.restore (p,0)

theorem analytic : AnalyticOnNhd ℝ C.restore C.U :=
  fun _ h => analyticAt_fst.prod (C.box.analytic_root _ h)

omit [FiniteDimensional ℝ P] in
theorem apply_restore (h : (p,w) ∈ C.U) : K (C.restore (p,w)) = w :=
  sub_eq_zero.mp (C.box.spec h).2

omit [FiniteDimensional ℝ P] in
theorem recover (h : (p,w) ∈ C.U) (hy : y ∈ closedBall x C.R) (he : K (p,y) = w) :
    C.restore (p,w) = (p,y) := Prod.ext rfl (C.box.unique h hy (sub_eq_zero.mpr he))

omit [FiniteDimensional ℝ P] in
theorem injOn : InjOn C.restore C.U := by
  rintro ⟨p,w⟩ hp ⟨q,v⟩ hq he
  have hf := congrArg Prod.fst he
  exact Prod.ext hf
    ((C.apply_restore hp).symm.trans ((congrArg K he).trans (C.apply_restore hq)))

omit [FiniteDimensional ℝ P] in
theorem anchor {ι : Type*} {t : Filter ι} {p : ι → P} {y : ι → E}
    (hp : Tendsto p t l) (hy : Tendsto y t (𝓝 x))
    (hw : Tendsto (fun i => K (p i,y i)) t (𝓝 0)) :
    ∀ᶠ i in t, (p i,K (p i,y i)) ∈ C.U ∧ C.restore (p i,K (p i,y i)) = (p i,y i) := by
  filter_upwards [(hp.prodMk hw).eventually C.large,hy.eventually (closedBall_mem_nhds _ C.pos)]
    with i hi hy
  exact ⟨hi,C.recover hi hy rfl⟩

theorem isolated_centre {Z : Type*} [Zero Z] {f : P × E → Z}
    (hp : (p,0) ∈ C.U) (hi : C.centre p ∈ isolatedZeros f) :
    p ∈ isolatedZeros (f ∘ C.centre) := by
  have hc : ContinuousAt C.centre p :=
    (C.analytic _ hp).continuousAt.comp (f := fun p => (p,0)) (continuousAt_id.prodMk continuousAt_const)
  exact Continuation.lift_isolated hc hi.1 (Eventually.of_forall fun u hu =>
    ⟨hu,fun h => congrArg Prod.fst h⟩) hi

end Coordinate
end Hilbert16.Elimination
