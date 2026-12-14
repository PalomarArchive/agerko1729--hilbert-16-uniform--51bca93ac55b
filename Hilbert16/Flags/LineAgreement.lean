module

public import Hilbert16.Flags.Traversal

@[expose] public section

/-! A discrepancy of order k between the two germs would give
different lateral limits after multiplication by the kth power
of the first independent scale. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout.Moving
open Expansion Gluing Transfer
variable {α : Type*} {β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {ε δ : ℝ}
  {q : ℕ} {Y : Type} {J K : Set Y} {R : β → TestPath.Bands (J → ℂ)} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}
  (W : Fin (n+1) → β × ℂ → ℂ) (X : ℕ → β × ℂ → Point n Y)
  {V : Point n Y → ℂ} {S : Support} {H : ℝ → Tree n Y q} {D : Tree n Y (n+1)}
  [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {g : Bool → Y → ℂ} {u : Exponent (n+1)} {c : Bool → ℂ}



variable {T W X} [m.NeBot] (h : T.Traversal W X J D) (hv : Tree.Lead J D u g d)
include h hv

theorem Traversal.line_agreement {v : Bool → ℂ → ℂ}
    (ha : ∀ σ,AnalyticAt ℂ (v σ) 0)
    (he : ∀ σ,∀ᶠ x in T.points 0 (T.zone 0),g σ (X 0 x).2 = v σ (T.Z 0 x)⁻¹) :
    v false =ᶠ[𝓝 0] v true := by
  let V := v false - v true
  have har : AnalyticAt ℂ V 0 := (ha false).sub (ha true)
  by_contra! hn
  have hz : ¬∀ᶠ z in 𝓝 0,V z = 0 := by
    intro hz
    exact hn (hz.mono fun z ht => sub_eq_zero.mp ht)
  obtain ⟨k,H,hH,hneq,hr⟩ := har.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
  let b := fun x => (T.Z 0 x)⁻¹
  let F := (-v true) ∘ b
  have hh : T.Regular 0 0 (T.zone 0) F :=
    regular_germ T.primary_inv (.of_forall fun x => (T.primary_hol x).inv (T.primary_ne _)) (ha true).neg
  let c : Bool → ℂ := fun σ => if σ then 0 else H 0
  have hg : ∀ σ,Tendsto (fun x => (g σ (X 0 x).2 + F x)*(T.Z 0 ^ k) x)
      (T.points 0 (T.zone 0)) (𝓝 (c σ)) := by
    intro σ
    cases σ
    · refine (hH.continuousAt.tendsto.comp T.primary_inv).congr' ?_
      filter_upwards [he false,T.primary_inv.eventually hr] with x hx hr
      change H (b x) = (g false (X 0 x).2 + -v true (b x)) * (T.Z 0 x)^k
      rw [hx,← sub_eq_add_neg]
      change H (b x) = V (b x) * (T.Z 0 x)^k
      rw [hr,sub_zero,smul_eq_mul,mul_comm _ (H _),mul_assoc,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (T.primary_ne _)),mul_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [he true] with x hx
    simp [c,hx,F,b]
  exact hneq (h.compare hv (T.primary_pow _ hh k) hg).1.symm

end Hilbert16.Flags.Layout.Moving
