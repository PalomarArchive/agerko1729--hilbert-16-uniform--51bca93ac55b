module

public import Hilbert16.Transfer.Tree.Fits

@[expose] public section

/-! Selecting a first surviving leaf requires only left
finiteness at each parent. Its budget and backstep do not
depend on the test family used to read its tree. -/

noncomputable section
namespace Hilbert16.Transfer

open Filter Set Topology Flags
variable {n q : ℕ} {Y : Type}

namespace Tree
variable {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {S : Support} {O : Set Y}

lemma null_step : (step V S H).Null O ↔ ∀ t, (H t).Null O := by
  constructor
  · exact fun h t w y hy => h (t::w) y hy
  intro h w y hy
  cases w with
  | nil => intro σ; rfl
  | cons t w => exact h t w y hy

def budget (S : Support) (s : ℝ) := insert s (S.cut (s+1))

inductive Lead (O : Set Y) : {q : ℕ} → Tree n Y q → Exponent q → (Bool → Y → ℂ) → ℕ → Prop
  | pair (F : Bool → Y → ℂ) : Lead O (.pair F) 0 F 0
  | step {q : ℕ} {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {S : Support} {s : ℝ}
      {v : Exponent q} {F : Bool → Y → ℂ} {d : ℕ} (earlier : ∀ t < s, (H t).Null O)
      (next : Lead O (H s) v F d) :
      Lead O (.step V S H) (Exponent.cons s v) F (3*(budget S s).card+1+d)

inductive First (O : Set Y) : {q : ℕ} → Tree n Y q → Exponent q → (Y → ℂ) → ℕ → Prop
  | pair (F : Bool → Y → ℂ) (he : EqOn (F false) (F true) O) : First O (.pair F) 0 (F true) 0
  | step {q : ℕ} {V : Point n Y → ℂ} {H : ℝ → Tree n Y q} {S : Support} {s : ℝ}
      {v : Exponent q} {F : Y → ℂ} {d : ℕ} (earlier : ∀ t < s, (H t).Null O)
      (next : First O (H s) v F d) :
      First O (.step V S H) (Exponent.cons s v) F (3*(budget S s).card+1+d)

variable {T : Tree n Y q} {v : Exponent q} {F : Bool → Y → ℂ} {d : ℕ}

theorem First.tip (f : Y → ℂ) : First O (tip (n := n) f) 0 f 0 := .pair (fun _ => f) (fun _ _ => rfl)

theorem Lead.diagonal (h : Lead O T v F d) (he : EqOn (F false) (F true) O) : First O T v (F true) d := by
  induction h with
  | pair => exact .pair _ he
  | step h _ ih => exact .step h (ih he)

lemma First.terminal {D : Tree n Y 0} {v : Exponent 0} {g : Y → ℂ} (h : First O D v g d) :
    (∀ x,x.2 ∈ O → D.root x = g x.2) ∧ d = 0 := by
  cases h with
  | pair F he =>
    refine ⟨fun x hx => ?_,rfl⟩
    change F (sign x) x.2 = F true x.2
    cases sign x
    · exact he hx
    rfl

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem Legal.lead (h : Legal O T) (ht : ¬ T.Null O) : ∃ v F d, Lead O T v F d ∧
    (∀ σ,AnalyticOnNhd ℂ (F σ) O) ∧ ∃ y ∈ O, ∃ σ,F σ y ≠ 0 := by
  induction T with
  | pair F =>
    refine ⟨0,F,0,.pair F,h,?_⟩
    by_contra! hn
    refine ht fun w y hy σ => ?_
    cases w with
    | nil => exact hn _ hy σ
    | cons _ _ => rfl
  | step V S H ih =>
    let X := {s | ¬ (H s).Null O}
    have hx : X.Nonempty := by
      by_contra! hn
      exact ht (null_step.mpr fun t => by_contra fun hh => (show t ∉ X by simp [hn]) hh)
    have hs : X ⊆ S.set := by
      intro s hh
      by_contra hn
      exact hh (by rw [h.1 _ hn]; exact null_zero _)
    have hf := (S.finite.mono hs).isWF
    let t := hf.min hx
    have he : ∀ s < t, (H s).Null O := fun s h => by_contra fun hn => h.not_ge (hf.min_le hx hn)
    obtain ⟨v,F,d,hd,ha,hb⟩ := ih t (h.2 t) (hf.min_mem hx)
    exact ⟨_,F,_,.step he hd,ha,hb⟩

theorem Legal.first (h : Legal O T) (ht : ¬ T.Null O)
    (he : ∀ v F d, Lead O T v F d → (∀ σ,AnalyticOnNhd ℂ (F σ) O) → EqOn (F false) (F true) O) :
    ∃ v F d, First O T v F d ∧ AnalyticOnNhd ℂ F O ∧ ∃ y ∈ O, F y ≠ 0 := by
  obtain ⟨v,F,d,hv,hF,y,hy,σ,hσ⟩ := h.lead ht
  have hh := he _ _ _ hv hF
  refine ⟨v,F true,d,hv.diagonal hh,hF true,y,hy,?_⟩
  cases σ
  · rwa [← hh hy]
  exact hσ

end Tree
end Hilbert16.Transfer
