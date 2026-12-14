module

public import Hilbert16.Flags.JointAccuracy

@[expose] public section

/-! Absorption of fixed operator norms into higher powers
on the punctured trial regions. -/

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


omit [Fintype ι] in
theorem height_gain (hh : Tendsto (Complex.im ∘ T.place) e (𝓝 0))
    (hn : ∀ᶠ x in e,(T.place x).im ≠ 0) (hrs : r < s) (C : ℝ) :
    ∀ᶠ x in e,C * R s x < R r x := by
  have ht : Tendsto (fun x => C*|(T.place x).im|^(s-r)) e (𝓝 0) := by
    simpa [zero_pow (by omega : s-r ≠ 0)] using (hh.abs.pow (s-r)).const_mul C
  filter_upwards [ht.eventually_lt_const zero_lt_one,hn] with x hx hn
  have hp : 0 < R r x := pow_pos (abs_pos.mpr hn) _
  rw [show R s x = |(T.place x).im|^(s-r)*R r x by unfold heightPow; rw [← pow_add];congr 1;omega,
    ← mul_assoc]
  exact (mul_lt_mul_of_pos_right hx hp).trans_eq (one_mul _)

omit [Fintype ι] in
theorem height_reserve (hh : Tendsto (Complex.im ∘ T.place) e (𝓝 0))
    (hn : ∀ᶠ x in e,(T.place x).im ≠ 0) (hrs : r < s) (C F : ℝ) :
    ∀ᶠ x in e,F*R (s+1) x ≤ R s x ∧ R (s+1) x + R s x*C ≤ R r x := by
  filter_upwards [height_gain hh hn (Nat.lt_succ_self s) F,
    height_gain hh hn (Nat.lt_succ_self s) 1,height_gain hh hn hrs (1+C)] with x hx ht hk
  exact ⟨hx.le,by nlinarith only [ht,hk]⟩

theorem inspected_disc (h : P.Inspected bg (T.sweep bg v (R s)) i v D y (discs e (R s))) :
    (∃ H : Site L i Γ (T.place ∘ Prod.fst) (discs e (R s)),Active H bg (lift y)) ∧
    (P.step v D).Guarded L bg i Γ (T.place ∘ Prod.fst) (discs e (R s)) ∧
    ∃ C ≥ (0:ℝ),∀ᶠ x in discs e (R s),‖P.speed L bg i v (Γ x)‖ ≤ C := by
  rw [regained_disc (T:=T) v (R s)]
  exact h

theorem accurate_disc
    (h : ∀ᶠ x in discs e (R s),P.Accurate bg (T.sweep bg v (R s)) i r k x) :
    ∀ᶠ x in discs e (R s),P.Capture L bg (i.val+1)
      (shift v (lowerPoint i (𝒂 x.1)) x.2) (R r x.1) := by
  filter_upwards [h] with x hx
  exact (joint_shift (T.anchor x.1) (T.place x.1) (T.ord x.1) v x.2).capture hx.1

end Profile
end Hilbert16.Flags.Layout
