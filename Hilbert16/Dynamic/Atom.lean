module

public import Hilbert16.Dynamic.Generated
public import Hilbert16.Flags.Atom

@[expose] public section

/-! Fitting a monomial requires control of its own scalar coefficient,
even when some ordinary slots are extended arbitrarily. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer Generated
variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {J K : Set Y} {ord : β × ℂ → Y} {g : Y → ℂ} {i : Fin (n+1)}

lemma OnBand.fixed {T : L.Moving m A B U p drift} (ho : T.OnBand ord K i) :
    ∀ᶠ x in m, (T.D x).moving.OnBand (fun u => ord (x,u.2)) K i := by
  filter_upwards [T.fixed ho.mem,T.fixed ho.hol] with x hm hh
  exact ⟨ho.compact,(T.D x).moving_far hm,(T.D x).moving_far hh⟩

lemma fixed_regular {G : β × ℂ → ℂ} (hr : ∀ i, T.Regular i 0 (T.zone i) G) :
    ∀ᶠ x in m, ∀ i, (T.D x).moving.Regular i 0 ((T.D x).moving.zone i) (fun u => G (x,u.2)) :=
  eventually_all.mpr fun i => (hr i).fixed.mono fun _ h => h.moving

variable [m.NeBot]

lemma Regular.negate {T : L.Moving m A B U p drift} {k} {O} {G : β × ℂ → ℂ}
    (h : T.Regular i k O G) : T.Regular i k O (-G) := by
  rw [← neg_one_mul]
  exact (Regular.constant (-1)).mul h

theorem fits_atom_motion [Driven drift] (h : q ≤ n+1) (e : Exponent q) (hA : 0 < A)
    (ho : T.OnBand ord K 0) (hg : AnalyticOnNhd ℂ g K) (hr : ∀ i, T.Regular i 0 (T.zone i) (g ∘ ord)) :
    T.Fits ord (Tree.atom h e g) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    have hs := (T.character_motion h hA e 0).mul (hr _)
    refine T.fits_single (hq := h) (V := Tree.atomFn h e g) ho Subset.rfl
      (Tree.legal_atom _ (Exponent.tail e) hg) (ih _ _) hs (Exponent.head e) ?_
    rw [T.atom_eval]
    change character (T.stack h) (.ofAdd e) * (g ∘ ord) = _
    rw [split_character _ e,T.first_character,remaining_character,T.stack_tail,mul_assoc]

end Hilbert16.Flags.Layout.Moving
