module

public import Hilbert16.Flags.ResponseFreeze
public import Hilbert16.Flags.ResponseCoordinates

@[expose] public section

/-! All lower scale responses are controlled by their values
and the ordinary jets, using the triangular balance equations. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Response
open Spectrum TrialSegment Implicit
variable {W V ι : Type}

open Layout Transfer
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℂ Y]
    (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1)) (P : Probe (Point n Y))
    (F : Point n Y → ℂ) (H : RowFormula n Y)

def slot (j : Fin (n+1)) (w : P.I) (t : ℂ) := (P.sample w t).1 j
def ordinary (w : P.I) (t : ℂ) := (P.sample w t).2

structure Slots : Prop where
  analytic : ∀ j, L.dep j → ∀ N, Orders P.l (Complex.re ∘ P.z) 0 N (Prod.snd ∘ P.point) (fun _ => bg j)
  balanced : ∀ᶠ w in P.l, ∀ᶠ t in 𝓝 (P.anchor w), L.Balanced bg (P.sample w t)
  value : ∀ j ≤ i, Rate P.l (Complex.re ∘ P.z) 0 (fun w => (P.point w).1 j)
  free : ∀ j ≤ i, ¬ L.dep j → ∀ N, Orders P.l (Complex.re ∘ P.z) 0 N P.anchor (slot P j)
  ord : ∀ N, Orders P.l (Complex.re ∘ P.z) 0 N P.anchor (ordinary P)

variable {L bg i P} (h : Slots L bg i P) (N : ℕ)
include h

omit [NormedSpace ℂ Y] in
theorem Slots.scale (j : Fin (n+1)) (hj : j ≤ i) :
    Orders P.l (Complex.re ∘ P.z) 0 N P.anchor (slot P j) := by
  classical
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hd : L.dep j
    swap; exact h.free j hj hd N
    let q (k) := fun w => (L.coeff j k:ℂ) • slot P k w
    let t := (∑ k,q k) + (fun w => bg j ∘ ordinary P w)
    have he : ∀ᶠ w in P.l, Complex.exp ∘ t w =ᶠ[𝓝 (P.anchor w)] slot P j w := by
      filter_upwards [h.balanced] with w hw
      filter_upwards [hw] with a ha
      simpa only [comp_apply,t,Finset.sum_apply,Pi.add_apply,q,Pi.smul_apply,smul_eq_mul,slot,ordinary] using (ha j hd).symm
    have ht (k) : Orders P.l (Complex.re ∘ P.z) 0 N P.anchor (q k) := by
      by_cases hk : L.coeff j k = 0
      · rw [show q k = fun _ _ => 0 by ext; simp [q,hk]]
        exact .const (.const P.large 0)
      have hl := (L.coeff_le_child hk).trans_lt (L.child_lt hd)
      exact (ih k hl (hl.le.trans hj)).scale (Rate.const P.large _)
    have hm : Orders P.l (Complex.re ∘ P.z) 0 N (Prod.snd ∘ P.point) (fun _ => bg j) :=
      h.analytic _ hd N
    have hg : Orders P.l (Complex.re ∘ P.z) 0 N P.anchor t :=
      (Orders.sum P.large Finset.univ (fun k _ => ht k)).add P.large
        (hm.comp (f := ordinary P) (x := P.anchor) P.large (h.ord N))
    have hv : Rate P.l (Complex.re ∘ P.z) 0 (fun w => Complex.exp (t w (P.anchor w))) :=
      (h.value j hj).congr (he.mono fun _ he => he.eq_of_nhds.symm)
    exact (hg.exp P.large hv).congr he

omit [NormedSpace ℂ Y] in
theorem Slots.lower : Orders P.l (Complex.re ∘ P.z) 0 N P.anchor (cutSample i P) := by
  have hh (j : Fin (n+1)) : Orders P.l (Complex.re ∘ P.z) 0 N P.anchor
      (fun w t => if j ≤ i then slot P j w t else 0) := by
    split
    · exact h.scale N j (by assumption)
    exact .const (.const P.large 0)
  exact (Orders.tuple P.large hh).pair P.large (h.ord N)

theorem Slots.sampling (hh : ∀ᶠ j in P.l, AnalyticAt ℂ (cutSample i P j) (P.anchor j)) :
    Sampling L bg i P := ⟨h.balanced,hh,h.lower⟩


end Hilbert16.Flags.Response
