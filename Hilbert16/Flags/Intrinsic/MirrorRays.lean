module

public import Hilbert16.Flags.Intrinsic.RaySet
public import Hilbert16.Flags.Intrinsic.MirrorPackets

@[expose] public section

/-! Reflection of active tests and both transitions for
a receding family at one fixed anchor. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.RaySet
open Transfer Complexify
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
  (P : RaySet L bg y) {i : Fin (n+1)}
local notation "T" => P.T
local notation "X" => P.X

def Symmetric (i : Fin (n+1)) (q : ℕ) := P.T.Reflects i (P.X q)

structure Reflects : Prop where
  base : P.Symmetric 0 0
  upper : ∀ i,P.Symmetric i (i.val+1)

variable {P} {s : Filter (P.β × ℂ)}

lemma Symmetric.smaller (hr : P.Symmetric i q) (h : ∀ δ ∈ Ioc (0:ℝ) 1,s ≤ (T).points 0 ((T).active i δ)) :
    X q ∘ reflectArg =ᶠ[s] star ∘ X q := by
  obtain ⟨δ,hδ,hg⟩ := ((TestPath.small_parameters one_pos).and hr).exists
  exact hg.filter_mono (h δ hδ)

variable (h : P.Reflects) (i : Fin (n+1))
include h
lemma Reflects.lower : P.Symmetric (prev i) i.val := by
  by_cases hi : i=0
  · subst i;exact h.base
  have hu : i.val=(prev i).val+1 := by
    have hz : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi
    change _ = i.val-1+1;omega
  rw [hu]
  exact h.upper _

theorem Reflects.sight [l.NeBot] : (P.sight i).Reflected (P.sight i) := by
  refine Sight.Reflected.of_mono ((h.upper i).mono fun δ hd => ?_)
  intro S hS
  change ∀ᶠ x in (T).points 0 ((T).active i δ),(X (i.val+1) x,x.2) ∈ S at hS
  change ∀ᶠ x in (T).points 0 ((T).active i δ),(star (X (i.val+1) x),conj x.2) ∈ S
  filter_upwards [((T).reflect_active i 0 δ).eventually hS,hd] with x hx hd
  simp only [comp_apply] at hd
  rwa [hd] at hx

private theorem pair (hu : ∀ δ ∈ Ioc (0:ℝ) 1,s ≤ (T).points 0 ((T).active i δ))
    (hl : ∀ δ ∈ Ioc (0:ℝ) 1,s ≤ (T).points 0 ((T).active (prev i) δ))
    (hv : Tendsto reflectArg s s) (hp : P.W i =ᶠ[s] coord i ∘ X (i.val+1))
    (hs : Tendsto (re ∘ P.W i) s atTop) :
    let j : Junction n (ι→ℂ) := ⟨P.β × ℂ,s,P.W i,hs,X (i.val+1),X i.val⟩
    j.MapsReflection j reflectArg := by
  have hb := (h.upper i).smaller hu
  exact ⟨hv,hb,(h.lower i).smaller hl,
    (hp.comp_tendsto hv).trans ((hb.fun_comp (coord i)).trans (hp.symm.fun_comp conj))⟩

theorem Reflects.joint : (P.joint i).reflect.Refines (P.joint i) :=
  (pair h i (fun _ hd _ h => ((T).collar_active i 0 hd).mono (fun _ he => he h))
    (fun _ hd => (T).narrow_child i 0 hd) ((T).reflect_narrow i 0) .rfl (P.tests.similar.narrow_large i 0)).refines

theorem Reflects.copies :
    (P.trace i).Copies (P.trace i) :=
  ⟨reflectArg,pair h i (fun _ hd => (T).flank_active i 0 hd) (fun _ hd => (T).flank_child_active i 0 hd)
    ((T).reflect_flank i 0) .rfl (P.tests.side.large i 0),.rfl⟩

lemma Reflects.delay (d : ℕ) : (P.delay d).Reflects :=
  ⟨h.base.mono fun _ hu => hu.filter_mono (P.T.delay_le d _ _),
    fun i => (h.upper i).mono fun _ hu => hu.filter_mono (P.T.delay_le d _ _)⟩

end Hilbert16.Flags.Layout.RaySet
