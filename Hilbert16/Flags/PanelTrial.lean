module

public import Hilbert16.Flags.PanelMotion
public import Hilbert16.Flags.PanelStep

@[expose] public section

/-! Test the derivative presentation on the segment between
the ordinary inputs of two consecutive layers. The trial
remains on the old lower graph. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags
open Transfer Expansion Spectrum Exponent
variable {n q : ℕ} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {D E : Tree n Y q} {J : Set Y}
local notation "X" => Point n Y
local notation "Ω" => X → ℂ

open TrialSegment Implicit
namespace Panels
variable {P Q : Panels n Y} {v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ}
    {u : (Y → ℂ) → Y → ℂ} {U : Tree n Y (q+1)}
def jets (v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ) (U : Tree n Y (q+1)) :
    ScalarArray (Point n Y → ℂ) :=
  fun t k x => ((v q)^[k] (U.next t.head).root) x / (k.factorial:ℂ)

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
@[simp] theorem jets_zero : jets v U 0 0 = (U.next 0).root := by
  ext; simp [jets]

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
@[simp] theorem jets_one : jets v U 0 1 = v q (U.next 0).root := by
  ext; simp [jets]

theorem Differentiates.iterated (h : P.Differentiates J v u q) {f : Point n Y → ℂ} (hf : f ∈ P.ring J q) (k : ℕ) :
    (v q)^[k] f ∈ P.ring J q := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [iterate_succ_apply']; exact h.ring ih

theorem Differentiates.jets (h : P.Differentiates J v u q) (hU : P.Fits J U) (t : Exponent 1) (k : ℕ) :
    Panels.jets v U t k ∈ P.ring J q := by
  let z : ℂ := (k.factorial:ℂ)⁻¹
  have hk := h.iterated (hU.next t.head).mem k
  have hs : (fun _ : Point n Y => z) ∈ P.ring J q := ⟨_,Fits.constant _,constant_root z⟩
  have he : Panels.jets v U t k = (v q)^[k] (U.next t.head).root * (fun _ => z) := by
    ext; exact div_eq_mul_inv ..
  rw [he];exact (P.ring J q).mul_mem hk hs

structure Trial (P : Panels n Y) (J : Set Y) (q : ℕ)
    (v : ℕ → (Point n Y → ℂ) → Point n Y → ℂ) (p : Junction n Y) where
  path : p.ι → ℝ → Point n Y
  distance : p.ι → ℂ
  old : {p with after := fun i => path i 1} ∈ P.casesAt q
  initial : (fun i => path i 0) =ᶠ[p.l] p.after
  smooth : ∀ f ∈ P.ring J q,∀ᶠ t in zone p.l,DifferentiableAt ℝ (f ∘ path t.1) t.2
  slow : ∀ f ∈ P.ring J q,StripRate p.l (Complex.re ∘ p.phase) 0 (fun i => f ∘ path i)
  defect : ∀ f ∈ P.ring J q,∀ a,StripRate p.l (Complex.re ∘ p.phase) a
    (fun i t => deriv (f ∘ path i) t - distance i * v q f (path i t))

variable {p : Junction n Y} (h : P.Differentiates J v u q) (a : P.Trial J q v p)

def Trial.track (hU : P.Fits J U) (t : ℝ) :
    ScalarTrack p.large (pullAt p.after) t a.distance (lowerTerms U (fun i => a.path i 1)) (jets v U) where
  values := fun k i => (v q)^[k] (U.next t).root ∘ a.path i
  valid := by
    have hm := h.iterated (hU.next t).mem
    refine ⟨fun k => a.smooth _ (hm k),fun k => a.slow _ (hm k),fun k b => ?_⟩
    simp only [iterate_succ_apply']
    exact a.defect _ (hm k) b
  child := by
    intro k b; apply Rate.zero
    filter_upwards [a.initial] with i hi
    change ((v q)^[k] (U.next t).root) (a.path i 0) / (k.factorial:ℂ) -
      ((v q)^[k] (U.next t).root) (p.after i) / (k.factorial:ℂ) = 0
    rw [hi,sub_self]
  parent := fun _ => Rate.zero (.of_forall fun _ => sub_self _)

end Panels

end Hilbert16.Flags
