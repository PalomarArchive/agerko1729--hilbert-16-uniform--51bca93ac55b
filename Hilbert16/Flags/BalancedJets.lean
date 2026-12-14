module

public import Hilbert16.Flags.ExponentialChain
public import Hilbert16.Flags.FrozenRows

@[expose] public section

/-! Triangular propagation of jet bounds in a balanced
family using only the free coordinates at or below the
active level. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β E Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n N : ℕ} (L : Layout f l n)
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {i : Fin (n+1)} {V : β → ℝ} {q : β → E → Point n Y} {x : β → E} {y : Y}
  {bg : Fin (n+1) → Y → ℂ}

theorem balanced_jets (hv : Tendsto V m atTop)
    (he : ∀ᶠ a in m,∀ᶠ z in 𝓝 (x a),L.Balanced bg (q a z))
    (hy : Tendsto (fun a => (q a (x a)).2) m (𝓝 y)) (hb : ∀ j,L.dep j → ContDiffAt ℝ N (bg j) y)
    (hg : ExpJets m V N (fun a z => (q a z).2) x)
    (h₀ : ∀ j ≤ i,ExpBound m V (fun a => (q a (x a)).1 j))
    (hf : ∀ j ≤ i,¬L.dep j → ExpJets m V N (fun a z => (q a z).1 j) x) :
    ExpJets m V N (fun a z => lowerPoint i (q a z)) x := by
  have hs (j : Fin (n+1)) : j ≤ i → ExpJets m V N (fun a z => (q a z).1 j) x := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      intro hj
      by_cases hd : L.dep j
      swap; exact hf j hj hd
      have h₁ (k : Fin (n+1)) : ExpJets m V N (fun a z => (L.coeff j k:ℂ)*(q a z).1 k) x := by
        by_cases h : L.coeff j k = 0
        · simpa [h] using ExpJets.const (N:=N) (x:=x) (fun _ => (0:ℂ)) (ExpBound.const hv 0)
        have hk := (L.coeff_le_child h).trans_lt (L.child_lt hd)
        exact (ih k hk (hk.le.trans hj)).smul _ hv
      have h₂ := ExpJets.fin_sum Finset.univ (fun k _ => h₁ k) hv
      have h₃ := (ExpJets.at_limit hv hy (hb j hd)).comp (x:=x) (f:=fun a z => (q a z).2) hg hv
      let H := fun a z => (∑ k,(L.coeff j k:ℂ)*(q a z).1 k) + bg j (q a z).2
      have hh : ExpJets m V N H x := h₂.add h₃ hv
      have hx : ∀ᶠ a in m,(fun z => Complex.exp (H a z)) =ᶠ[𝓝 (x a)] fun z => (q a z).1 j :=
        he.mono fun _ h => h.mono fun _ h => (h _ hd).symm
      exact (hh.exponential hv ((h₀ j hj).of_le (hx.mono fun _ h => (congrArg norm h.eq_of_nhds).le))).congr hx
  have hf (j : Fin (n+1)) : ExpJets m V N (fun a z => if j ≤ i then (q a z).1 j else 0) x := by
    by_cases hj : j ≤ i
    · simpa only [ite_eq_left hj] using hs j hj
    simpa only [ite_eq_right hj] using ExpJets.const (N:=N) (x:=x) (fun _ => (0:ℂ)) (ExpBound.const hv 0)
  exact (ExpJets.pi hf hv).prodMk hg hv

end Hilbert16.Flags.Layout


