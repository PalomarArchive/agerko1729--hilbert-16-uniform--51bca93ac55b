module

public import Hilbert16.Interior.Presented

@[expose] public section

/-!
# Compact homogeneous coordinates for unbounded intermediate values

The physical image still admits a compact analytic presentation
when it is bounded. The intermediate quantities and parameters
can be arbitrarily large.
-/

noncomputable section
open Set
namespace Hilbert16.Projection

variable {α β E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem container [FiniteDimensional ℝ E] {K : Set E} (hk : IsCompact K) :
    ∃ U : Set E, K ⊆ U ∧ Basic (fun _ : α => U) := by
  let B : Domain (ℝ × E) := Domain.whole
  let f := B.tilted 0
  have hf (z) : AnalyticAt ℝ f z := B.analytic_tilted _ _ (mem_univ z)
  obtain ⟨R,hR⟩ := ((isCompact_singleton (x := (0:ℝ))).prod hk).bddAbove_image
    (show ContinuousOn f _ from (continuous_iff_continuousAt.mpr fun z => (hf z).continuousAt).continuousOn)
  let g := fun z => R+1 - f z
  have hg (z) : AnalyticAt ℝ g z := analyticAt_const.sub (hf z)
  let V := B.restrict g (fun z _ => hg z)
  let G : Datum ℝ E ℝ := ⟨V,Prod.fst,fun _ _ => analyticAt_fst⟩
  let L := {z ∈ B.U | f z ≤ R+1}
  have hL : CompactData G Prod.snd L := by
    refine ⟨B.compact_sublevel _ _,fun _ hz => ⟨hz.1,(sub_pos.mp hz.2).le⟩,
      fun _ _ => analyticAt_fst,?_,fun _ _ => analyticAt_snd⟩
    intro i
    exact Fin.cases (fun z _ => hg z) (fun j => Fin.elim0 j) i
  refine ⟨id '' G.fibre 0,fun x hx => ?_,.of_data G (fun _ => 0) Prod.snd L hL⟩
  have hb : f (0,x) ≤ R := hR ⟨(0,x),⟨mem_singleton _,hx⟩,rfl⟩
  exact ⟨x,⟨⟨mem_univ _,sub_pos.mpr (hb.trans_lt (lt_add_one _))⟩,rfl⟩,rfl⟩

def Encoded (s : α → Set E) : Prop :=
  ∃ t : α → Set (ℝ × E), Presented t ∧ (∀ a y, y ∈ t a → 0 < y.1) ∧
    ∀ a x, x ∈ s a ↔ ∃ r : ℝ, (r,r • x) ∈ t a

variable {s : α → Set E}

theorem Presented.encoded (h : Presented s) : Encoded s := by
  let f := fun x : E => ((1:ℝ),x)
  refine ⟨_,h.map f (fun _ => analyticAt_const.prod analyticAt_id),?_,?_⟩
  · rintro _ _ ⟨_,_,rfl⟩; exact zero_lt_one
  intro a x
  constructor
  · exact fun h => ⟨1,x,h,by simp [f]⟩
  rintro ⟨r,y,hy,he⟩
  have hr : 1 = r := congrArg Prod.fst he
  have h : y = x := by simpa [f,← hr] using congrArg Prod.snd he
  exact h ▸ hy

namespace Encoded

theorem bounded [FiniteDimensional ℝ E] (h : Encoded s) {K : Set E} (hk : IsCompact K)
    (hs : ∀ a, s a ⊆ K) : Presented s := by
  obtain ⟨U,hu,hU⟩ := container (α := α) hk
  obtain ⟨t,ht,_,he⟩ := h
  have hh : s = fun a => Prod.fst '' {z ∈ U ×ˢ t a | z.2.1 • z.1-z.2.2 = 0} := by
    ext a x
    constructor
    · intro h
      obtain ⟨r,hr⟩ := (he a x).mp h
      exact ⟨(x,r,r • x),⟨⟨hu (hs a h),hr⟩,sub_self _⟩,rfl⟩
    rintro ⟨⟨x,r,y⟩,⟨⟨_,hy⟩,he'⟩,rfl⟩
    exact (he a _).mpr ⟨r,by rw [sub_eq_zero.mp he']; exact hy⟩
  rw [hh]
  exact (((Presented.basic hU).prod ht).equation _
    (fun _ => ((analyticAt_fst.comp analyticAt_snd).smul analyticAt_fst).sub
      (analyticAt_snd.comp analyticAt_snd))).map _ (fun _ => analyticAt_fst)

theorem reparam (h : Encoded s) (f : β → α) : Encoded (fun b => s (f b)) := by
  obtain ⟨t,ht,hp,he⟩ := h
  exact ⟨_,ht.reparam f,fun b => hp (f b),fun b => he (f b)⟩

theorem union {u : α → Set E} (h : Encoded s) (g : Encoded u) : Encoded (fun a => s a ∪ u a) := by
  obtain ⟨t,ht,hp,he⟩ := h
  obtain ⟨w,hw,hq,hf⟩ := g
  exact ⟨_,ht.union hw,fun _ _ h => h.elim (hp _ _) (hq _ _),fun a x => by
    simp only [mem_union,he,hf,exists_or]⟩

theorem empty : Encoded (fun _ : α => (∅ : Set E)) := Presented.empty.encoded

theorem all {ι : Type} [Fintype ι] {s : ι → α → Set E} (hs : ∀ i, Encoded (s i)) :
    Encoded (fun a => ⋃ i, s i a) := by
  classical
  have h (k : Finset ι) : Encoded (fun a => ⋃ i ∈ k, s i a) := by
    induction k using Finset.induction_on with
    | empty => simpa using (empty (α := α) (E := E))
    | insert i k _ ih => simpa using (hs i).union ih
  simpa using h Finset.univ

private theorem shrink (x : E) : ∃ d : ℝ, 0 < d ∧ (d,d • x) ∈ Metric.closedBall (0 : ℝ × E) 1 := by
  let d := (1+‖x‖)⁻¹
  have h : 0 < 1+‖x‖ := by positivity
  have hp : 0 < d := inv_pos.mpr h
  refine ⟨d,hp,mem_closedBall_zero_iff.mpr ?_⟩
  simp only [Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_of_pos hp,max_le_iff]
  exact ⟨(inv_le_one₀ h).mpr (by linarith [norm_nonneg x]),(inv_mul_le_iff₀ h).mpr (by linarith)⟩

theorem univ [FiniteDimensional ℝ E] : Encoded (fun _ : α => (Set.univ : Set E)) := by
  obtain ⟨U,hu,hU⟩ := container (α := α) (isCompact_closedBall (0:ℝ × E) 1)
  refine ⟨_,(Presented.basic hU).positive Prod.fst (fun _ => analyticAt_fst),fun _ _ h => h.2,?_⟩
  intro a x
  obtain ⟨d,hd,hx⟩ := shrink x
  exact iff_of_true (mem_univ _) ⟨d,hu hx,hd⟩

theorem parameter [FiniteDimensional ℝ E] (p : α → E) : Encoded (fun a => {p a}) := by
  choose d hd ht using fun a => shrink (p a)
  let t := fun a => (d a,d a • p a)
  refine ⟨_,.basic (Basic.parameter (p := t) (isCompact_closedBall _ _) ht),?_,?_⟩
  · rintro a _ rfl; exact hd a
  intro a x
  constructor
  · rintro rfl; exact ⟨d a,rfl⟩
  rintro ⟨r,he⟩
  have hr : r = d a := congrArg Prod.fst he
  subst r
  exact smul_right_injective E (hd a).ne' (congrArg Prod.snd he)

end Encoded
end Hilbert16.Projection

