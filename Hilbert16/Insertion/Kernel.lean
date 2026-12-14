module

public import Hilbert16.Insertion.WidthLimits

@[expose] public section

/-!
# Conditioning in the inserted direction

Every derivative of an old node vanishes on the kernel
of the old projection. Each new logarithm costs at most
one there once its argument exceeds one. This gives a
uniform estimate even if some old nodes are arbitrarily
large compared with the width.
-/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion.Extension
open Flags Elimination
variable {α : Type} {D : System α} {w : ℕ → ℝ} (T : Extension D w)

def high : Set (Space T.E.f) := {q | ∀ j, T.E.M.dep j → 1 ≤ T.E.node j q}

theorem high_of_ordered {ι : Type*} {l : Filter ι} {p : ι → Space T.E.f}
    (ho : T.E.Ordered p l) : ∀ᶠ i in l, p i ∈ T.high :=
  eventually_all.mpr fun j => ((ho.grows j).eventually_ge_atTop 1).mono fun _ he _ => he

def slope (u : Space T.E.f → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ T.high, ∀ v, T.old v = 0 → ‖fderiv ℝ u q v‖ ≤ C * ‖fderiv ℝ T.logWidth q v‖

private def controlled : Submodule ℝ (α × ℝ → ℝ) where
  carrier := {z | ∃ u, Represents T.E.f z u ∧ T.slope u}
  zero_mem' := by
    refine ⟨0,⟨fun _ => analyticAt_const,fun _ _ => rfl⟩,0,le_rfl,?_⟩
    intro q _ v _
    simp
  add_mem' := by
    rintro x y ⟨u,hu,C,hC,hb⟩ ⟨t,ht,B,hB,hc⟩
    refine ⟨u+t,⟨fun z => (hu.1 _).add (ht.1 _),fun a h => congrArg₂ (·+·) (hu.2 a h) (ht.2 a h)⟩,
      C+B,add_nonneg hC hB,?_⟩
    intro q hq v hv
    rw [fderiv_add (hu.1 q).differentiableAt (ht.1 q).differentiableAt,add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hb q hq v hv) (hc q hq v hv))
  smul_mem' := by
    rintro c x ⟨u,hu,C,hC,hb⟩
    refine ⟨c • u,⟨fun z => (hu.1 z).const_smul,fun a h => congrArg (c • ·) (hu.2 a h)⟩,
      ‖c‖*C,mul_nonneg (norm_nonneg _) hC,?_⟩
    intro q hq v hv
    rw [((hu.1 q).differentiableAt.hasFDerivAt.const_smul c).fderiv,smul_apply,norm_smul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb q hq v hv) (norm_nonneg _)

theorem slope_node {x : α × ℝ → ℝ} {u : Space T.E.f → ℝ} (hx : x ∈ T.E.f.nodes)
    (hu : Represents T.E.f x u) : T.slope u := by
  have hb : ∀ z ∈ T.E.f.nodes, z ∈ T.controlled := by
    refine T.add.forward _ ?_ ⟨T.logWidth,T.add.log_spec T.E.M.valid,1,zero_le_one,fun _ _ _ _ => by rw [one_mul]⟩ ?_
    · intro z hz
      rw [nodes] at hz
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hz
      obtain ⟨u,hu,hv⟩ := representatives D.M.valid (Submodule.subset_span hx)
      refine ⟨u ∘ T.old,⟨fun y => (hu _).comp (T.old.analyticAt y),fun a ha => hv _ (T.add.active_fst ha)⟩,
        0,le_rfl,?_⟩
      intro q _ v he
      rw [((hu _).differentiableAt.hasFDerivAt.comp q T.old.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply,he,map_zero,norm_zero,zero_mul]
    rintro z hz ⟨u,hu,C,hC,hb⟩
    refine ⟨Real.log ∘ u,⟨fun q => (analyticAt_log (T.E.positive hu hz q)).comp (hu.1 q),
      fun a ha => congrArg Real.log (hu.2 a ha)⟩,C,hC,?_⟩
    obtain ⟨j,hj⟩ := T.E.M.index.surjective ⟨z,T.E.M.valid.dep hz⟩
    have he : T.E.M.scale j = z := congrArg Subtype.val hj
    have hd : T.E.M.dep j := by change T.E.M.scale j ∈ _; rwa [he]
    intro q hq v hv
    have hl : 1 ≤ u q := by rw [T.E.equal hu (he ▸ T.E.spec j)]; exact hq _ hd
    have hh : HasFDerivAt (Real.log ∘ u) ((u q)⁻¹ • fderiv ℝ u q) q :=
      (hu.1 q).differentiableAt.hasFDerivAt.log (zero_lt_one.trans_le hl).ne'
    rw [hh.fderiv,smul_apply,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (u q)⁻¹)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hl)).trans (hb q hq v hv)
  obtain ⟨v,hv,he⟩ := hb x hx
  rwa [T.E.equal hv hu] at he

end Hilbert16.Insertion.Extension
