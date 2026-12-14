module

public import Hilbert16.Flags.JointScale

@[expose] public section

/-! Extension by a pivot on punctured discs. The trial
radius is chosen before the desired order of approximation. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}

open Deck TargetFamily
variable {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
local notation "𝒞" => (fun x => request d (φ x) (T.place x) (T.ord x))

variable {r s : ℕ} {e : Filter β}
local notation "𝒂" => proposed bg T
local notation "𝒃" => P.regained bg T i
local notation "𝓕" => Tree.root (D.centralBranch (i.val+1))
local notation "R" => T.heightPow
local notation "Γ" => (uncurry (fun x => P.arc L bg i v (𝒂 x)))


open Implicit
local notation "Λ" => (discs e (R s))
local notation "𝒯" => (T.sweep bg v (R s))

theorem accurate_search (hrs : r < s) (hd : s+1 < d) (hk : k < d)
    (hh : Tendsto (Complex.im ∘ T.place) e (𝓝 0)) (hn : ∀ᶠ x in e,(T.place x).im ≠ 0)
    (hw : P.Inspected bg 𝒯 i v D y Λ)
    (hr : ∀ᶠ x in Λ,P.Accurate bg 𝒯 i r 0 x)
    {r' : ℕ} (ha : ∀ᶠ x in e,P.Accurate bg T i r' d x)
    (hz : ∀ᶠ x in e,‖𝓕 (𝒃 x)‖ ≤ R d x) :
    ∀ᶠ x in e,(P.step v D).Accurate bg T i (s+1) k x := by
  obtain ⟨⟨H,h⟩,⟨hg,⟨S,hS⟩,c,W,hW⟩,C,hC,hv⟩ := inspected_disc hw
  obtain ⟨F,hF⟩ := P.offset_split v D
  let J := DiscEstimate.gradient c⁻¹
  let K := 2*‖J‖
  let V := 1+2*(C+1)*K
  have he (x : β) : R d x+2*(C+1)*(K*R d x) = V*R d x := by dsimp only [V];ring
  have he₁ : ∀ᶠ x in e,2*‖J (𝓕 (P.arc L bg i v (𝒂 x) 0))‖ ≤ K*R d x ∧ K*R d x ≤ R s x := by
    filter_upwards [hz,height_gain hh hn (Nat.lt_trans (Nat.lt_succ_self s) hd) K] with x hz ht
    rw [regained_zero]
    refine ⟨?_,ht.le⟩
    dsimp only [K];rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((J.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))) (by norm_num)
  have he₂ : ∀ᶠ x in e,‖(P.arc L bg i v (𝒂 x) 0).2-(𝒂 x).2‖ ≤ R d x ∧
      R d x+2*(C+1)*(K*R d x) < R (s+1) x := by
    filter_upwards [ha,height_gain hh hn hd V] with x ha ht
    rw [regained_zero,he];exact ⟨ha.2,ht⟩
  have hm := capture_radius (a:=𝒂) (err:=fun x => K*R d x) (S₁:=R r) (r₁:=R (s+1))
    hF (accurate_disc hr) h hg hS (hW.mono fun _ h => h.1) hC hv
    (height_reserve hh hn hrs ‖v‖ ‖F‖) (.of_forall fun _ => pow_nonneg (abs_nonneg _) _) he₁ he₂
  filter_upwards [hm,height_gain hh hn hk V] with x hm ht
  exact ⟨hm.1,hm.2.trans ((he x).le.trans ht.le)⟩

end Profile
end Hilbert16.Flags.Layout
