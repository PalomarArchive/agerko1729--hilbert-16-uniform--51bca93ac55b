module

public import Hilbert16.Flags.Structure

@[expose] public section

/-!
# Perturbing an ordered flag

The limit filter of neighborhoods keeps all strict estimates on
continuous nodes. A non-strict height comparison costs at most
one extra exponential. Refine by an ultrafilter to decide
borderline comparisons without changing the flag equations.
-/

noncomputable section
open Function Filter Asymptotics Set Topology
open scoped Classical
namespace Hilbert16.Flags

variable {α : Type*} [TopologicalSpace α] {f : Frame α} {l k : Filter α}
  {x y d : α → ℝ} {n : ℕ}

structure Nearby (f : Frame α) (l k : Filter α) : Prop where
  le : k ≤ l.bind 𝓝
  continuous : ∀ x ∈ f.nodes, ∀ᶠ a in l, ContinuousAt x a

namespace Nearby
variable (h : Nearby f l k)
include h

lemma scale (hx : x ∈ f.scales) : ∀ᶠ a in l, ContinuousAt x a :=
  h.continuous x (Finset.mem_union_left _ hx)

lemma logScale (hf : f.Valid l) (hx : x ∈ f.scales) : ∀ᶠ a in l, ContinuousAt (log x) a := by
  filter_upwards [h.scale hx,(hf.scales.grows _ hx).eventually_gt_atTop 0] with a ha hz
  exact ha.log hz.ne'

lemma strict (hx : ∀ᶠ a in l, ContinuousAt x a) (hy : ∀ᶠ a in l, ContinuousAt y a)
    (he : ∀ᶠ a in l, x a < y a) : ∀ᶠ a in k, x a < y a := by
  refine h.le (eventually_bind.mpr ?_)
  filter_upwards [hx,hy,he] with a hx hy he
  exact hx.eventually_lt hy he

lemma grows (hx : ∀ᶠ a in l, ContinuousAt x a) (hg : Tendsto x l atTop) :
    Tendsto x k atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  exact (h.strict (Eventually.of_forall fun _ => continuousAt_const) hx
    (hg.eventually_gt_atTop b)).mono fun _ ha => ha.le

lemma converges {E : Type*} [TopologicalSpace E] {g : α → E} {b : E}
    (hc : ∀ᶠ a in l, ContinuousAt g a) (hg : Tendsto g l (𝓝 b)) : Tendsto g k (𝓝 b) := by
  intro s hs
  obtain ⟨t,ht,ho,hb⟩ := mem_nhds_iff.mp hs
  refine h.le (eventually_bind.mpr ?_)
  filter_upwards [hc,hg.eventually (ho.mem_nhds hb)] with a ha hga
  exact ha (mem_of_superset (ho.mem_nhds hga) ht)

lemma small (hx : ∀ᶠ a in l, ContinuousAt x a) (hy : ∀ᶠ a in l, ContinuousAt y a)
    (hg : Tendsto y l atTop) (he : x =o[l] y) : x =o[k] y := by
  refine (isLittleO_iff_tendsto' (((h.grows hy hg).eventually_gt_atTop 0).mono
    (fun _ ha hz => (ha.ne' hz).elim))).mpr (h.converges ?_ he.tendsto_div_nhds_zero)
  filter_upwards [hx,hy,hg.eventually_gt_atTop 0] with a hx hy ha
  exact hx.div hy ha.ne'

lemma smallScale (hf : f.Valid l) (hx : x ∈ f.scales) (hy : y ∈ f.scales)
    (he : x =o[l] y) : x =o[k] y :=
  h.small (h.scale hx) (h.scale hy) (hf.scales.grows _ hy) he

lemma below [k.NeBot] (hd : f.HeightOrder l) (hx : x ∈ f.scales) (hy : y ∈ f.scales) :
    Below l x y ↔ Below k x y := by
  have ha (j : ℕ) : ∀ᶠ a in l, ContinuousAt (Real.exp^[j] ∘ y) a :=
    (h.scale hy).mono fun _ ha => (Real.continuous_exp.iterate _).continuousAt.comp ha
  constructor
  · rintro ⟨j,hj⟩
    have he : ∀ᶠ a in l, x a < (Real.exp^[j+1] ∘ y) a := by
      filter_upwards [hj] with a hy
      rw [comp_apply,iterate_succ_apply']
      exact hy.trans_lt ((lt_add_one _).trans_le (Real.add_one_le_exp _))
    exact ⟨j+1,(h.strict (h.scale hx) (ha _) he).mono fun _ he => he.le⟩
  rintro ⟨j,hj⟩
  rcases hd x hx y hy j with he|he
  · exact he
  obtain ⟨a,ha,hb⟩ := (hj.and (h.strict (ha j) (h.scale hx) he)).exists
  exact (ha.not_gt hb).elim

lemma height [k.NeBot] (hd : f.HeightOrder l) (hx : x ∈ f.scales) (hy : y ∈ f.scales) :
    SameHeight l x y ↔ SameHeight k x y :=
  and_congr (h.below hd hx hy) (h.below hd hy hx)

theorem valid (hf : f.Valid l) : f.Valid k := by
  refine ⟨⟨fun x hx => h.grows (h.scale hx) (hf.scales.grows x hx),?_⟩,hf.dep,?_,?_⟩
  · intro x hx y hy hn
    exact (hf.scales.order x hx y hy hn).imp (h.smallScale hf hx hy) (h.smallScale hf hy hx)
  · intro z hz
    obtain ⟨b,hb⟩ := hf.ordinary _ hz
    exact ⟨b,h.converges (h.continuous _ (Finset.mem_union_right _ hz)) hb⟩
  intro z hz
  refine Submodule.span_mono ?_ (hf.triangular _ hz)
  rintro x ((⟨hx,he⟩|hx)|hx)
  · exact Or.inl (Or.inl ⟨hx,h.smallScale hf hx (hf.dep hz) he⟩)
  · exact Or.inl (Or.inr hx)
  · exact Or.inr hx

lemma affine (hx : x ∈ Submodule.span ℝ (insert 1 (↑f.ordinary : Set (α → ℝ)))) :
    ∀ᶠ a in l, ContinuousAt x a := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl|hx
    · exact Eventually.of_forall fun _ => continuousAt_const
    · exact h.continuous _ (Finset.mem_union_right _ hx)
  | zero => exact Eventually.of_forall fun _ => continuousAt_const
  | add x y _ _ hx hy => exact hx.mp (hy.mono fun _ h' h => h.add h')
  | smul c x _ hx => exact hx.mono fun _ h => h.const_smul c

variable [k.NeBot] (L : Layout f l n)

include L in
theorem saturated : f.Saturated k := by
  intro d hd x hx hb
  have hd' := L.valid.dep hd
  have hx' := (Finset.mem_sdiff.mp hx).1
  exact h.small (h.logScale L.valid hx') (h.logScale L.valid hd')
    (grows_log (L.valid.scales.grows _ hd'))
    (L.saturation _ hd _ hx ((h.height L.heights hd' hx').mpr hb))

def equation (hd : d ∈ f.dependent) (e : Frame.Equation f l d) : Frame.Equation f k d where
  coeff := e.coeff
  background := e.background
  child := e.child
  positive := e.positive
  height := (h.height L.heights (L.valid.dep hd) e.child.2).mp e.height
  smaller := h.smallScale L.valid e.child.2 (L.valid.dep hd) e.smaller
  leading x hx hp hn := h.smallScale L.valid hx e.child.2 (e.leading _ hx hp hn)
  affine := e.affine
  converges := e.converges.imp fun _ ht => h.converges (h.affine e.affine) ht
  identity := e.identity
  remainder := by
    refine h.small ?_ (h.scale e.child.2) (L.valid.scales.grows _ e.child.2) e.remainder
    filter_upwards [h.logScale L.valid (L.valid.dep hd),h.scale e.child.2] with a ha hb
    exact ha.sub (hb.const_smul _)

def layout (hd : f.Decided k) : Layout f k n where
  valid := h.valid L.valid
  saturation := h.saturated L
  heights := hd.heightOrder
  index := L.index
  order := by
    have ht i j (he : i < j) := h.smallScale L.valid (L.index i).2 (L.index j).2 ((L.order i j).mp he)
    refine fun i j => ⟨ht i j,fun he => ?_⟩
    have hn := not_littleO_self ((h.valid L.valid).scales.grows _ (L.index i).2)
    rcases lt_trichotomy i j with hij|rfl|hji
    · exact hij
    · exact (hn he).elim
    · exact (hn (he.trans (ht _ _ hji))).elim
  eqn _ hz := h.equation L hz (L.eqn _ hz)

end Nearby

omit [TopologicalSpace α] in
theorem Frame.decided_ultra (f : Frame α) (u : Ultrafilter α) : f.Decided ↑u :=
  fun _ _ _ _ _ => Ultrafilter.eventually_or.mp (Eventually.of_forall fun _ => le_or_gt _ _)

end Hilbert16.Flags
