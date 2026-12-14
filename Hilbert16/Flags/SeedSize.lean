module

public import Hilbert16.Flags.ZoneHolomorphic
public import Hilbert16.Flags.AnalyticExpJets

@[expose] public section

/-! Implicit solutions of intermediate equations
along a Taylor approximation to the real branch. -/

noncomputable section
open Function Set Filter Topology Metric Complex Asymptotics
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.ArcCenters
open Complexify Transfer BandRoot
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B : ℝ} {y : ι → ℝ} (P : L.ArcCenters m B y)
  (bg : Fin (n+1) → (ι → ℂ) → ℂ) (w : ι → ℝ) (F : Point n (ι → ℂ) → ℂ)
  (φ : β → ℂ → ι → ℂ)

variable {P bg w F φ} {v : β → ℝ} {d : ℕ}
  {c : ℝ} [l.NeBot] {W₀ : Filter (Point n (ι → ℂ))}
  (hg : ∀ j,L.dep j → AnalyticAt ℂ (bg j) (lift y))
  (hs : ∀ᶠ z in 𝓝 (lift y),∀ j,L.dep j → bg j (conj ∘ z) = conj (bg j z))
  (hp : L.PivotProfile y bg (lift w) F c W₀) (hi : L.incoming y bg F)
  (ha : P.Data φ) (hv : Tendsto v m (𝓝 0))
local notation "H" => P.equation bg w F φ

include hg hs hp hi ha hv in
lemma Data.seed_limit (d : ℕ) :
    Tendsto (fun x => seed (H x) d (P.atHeight v x)) m (𝓝 0) := by
  obtain ⟨g,h⟩ := ha.branch hg hs hp hi
  let R := Corrects.proxy hg hs hp ha h
  have h₀ := continuous_ofReal.continuousAt.tendsto.comp (P.real_solve hg hs hp).1
  have h₁ (k : ℕ) (hk : 0 < k) : Tendsto (R.piece v k) m (𝓝 0) := by
    have hh := ((hv.pow k).div_const k.factorial).smul (((R.limits hg hs hp k hk).1).const_mul (Complex.I^k))
    rw [mul_zero,smul_zero] at hh
    exact hh
  have h₂ := tendsto_finsetSum Finset.univ (fun (j : Fin (d+2)) _ => h₁ (j.val+1) (by omega))
  have h₃ := h₀.add h₂
  simp only [ofReal_zero,Finset.sum_const_zero,add_zero] at h₃
  exact h₃.congr' ((Corrects.seed_eq hg hs hp ha h v d).mono fun _ h => h.symm)

omit [l.NeBot] in
lemma Around.expjets (ha : P.Around φ) (hv : Tendsto v m (𝓝 0)) {e : Filter β} (he : e ≤ m)
    {V : β → ℝ} (hV : Tendsto V e atTop) (N : ℕ) : ExpJets e V N φ (P.atHeight v) := by
  obtain ⟨r,hr,K,_,ha⟩ := ha
  refine ExpJets.disc (M:=K) hV (half_pos hr.1) ?_
  filter_upwards [ha.filter_mono he,(hv.abs.eventually_le_const (by rw [abs_zero];exact half_pos hr.1 : |(0:ℝ)| < r/2)).filter_mono he]
    with x hx hv z hz
  refine hx _ (mem_closedBall.mpr ((dist_triangle z (P.atHeight v x) _).trans ?_))
  have hh : dist (P.atHeight v x) (P.u x:ℂ) = |v x| := by simp [atHeight,Flags.point,dist_eq_norm]
  rw [hh]
  exact (add_le_add (mem_closedBall.mp hz) hv).trans_eq (add_halves _)

end Hilbert16.Flags.Layout.ArcCenters


