module

public import Hilbert16.Transfer.One.Passage

@[expose] public section

/-! Release the smoothed sum at its leading logarithmic
child. Arbitrarily high exponential order there requires
only a fixed finite number of inverse powers. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


open Transfer
variable {r : Fin (n+1)} {M C ρ γ : ℝ} {c : Fin (n+1) → ℝ}
  {g : One.Columns (β × ℂ)} {E : ℕ → One.Cutoff ρ} {v u : ℕ}

def finiteRow (c : Fin (n+1) → ℝ) (r : Fin (n+1)) (γ ρ : ℝ) (G : β × ℂ → ℂ)
    (g : One.Columns (β × ℂ)) (v N : ℕ) : β × ℂ → ℂ :=
  let Q := T.action c r ρ G
  One.child γ (T.layer c (Finset.Iic (L.child r))+G) Q
    (fun k j x => Gevrey.sum (fun a => One.Cutoff.term Q (g k j) a x) N) v

lemma child_lower (hr : L.dep r) (k) :
    ∀ᶠ x in T.points k (T.zone (L.child r)), 8/T.M * T.re (L.child r) x ≤ (T.logScale r x).re := by
  filter_upwards [T.here _ _] with x hx
  let D := T.D x.1
  have h := D.strip _ _ (D.zone_sector _ hx.1)
  have hs := h.leading r hr rfl p D.exponent (D.zone_buffer hx.1)
  have ht := h.amplitude.2
  rw [← (T.common _).1,div_mul_eq_mul_div,div_le_iff₀ D.fixed.pos]
  change 8*(Complex.exp (L.path (T.a x.1) (T.b x.1) (L.child r) x.2)).re ≤
    (L.path (T.a x.1) (T.b x.1) r x.2).re * D.M
  linarith only [ht,hs]

lemma Growth.estimate {T : L.Moving m A B U p} (hg : T.Growth i k O G) :
    ∃ s : ℝ, Expansion.Estimate (T.points k O) (T.re i) G s := by
  obtain ⟨H,_,J,_,h⟩ := hg
  refine ⟨-H,J,?_⟩
  simpa only [re,neg_mul,sub_neg_eq_add,add_comm] using h

variable {T} [l.NeBot] [m.NeBot]
namespace OnePassage
variable (H : T.OnePassage c r γ G E g F M C)
include H

lemma release_column (hu : u ≤ v) (N : ℕ) :
    Expansion.Estimate (T.points 0 (T.zone (L.child r))) (T.re (L.child r))
      (One.smooth E (T.modulus r) (T.action c r ρ G) g v u -
        fun x => Gevrey.sum (fun a => One.Cutoff.term (T.action c r ρ G) (g v u) a x) N)
      ((N:ℝ)*(8/T.M)) := by
  have ht := (E v).fixed H.rate (H.path.large 0)
    ((H.path.shape H.rate H.inputs.bound).mono fun _ h => h.1) (H.inputs.coeff _ _ hu) N
  let P := 2*Gevrey.major (E v).C ((E v).K/(ρ/2)) N
  refine ⟨P,?_⟩
  filter_upwards [ht,T.child_lower H.path.dep 0] with x ht hl
  refine ht.trans ?_
  change P / Real.exp (T.logScale r x).re ^ N ≤ _
  rw [Real.exp_sub,← Real.exp_nat_mul]
  refine div_le_div₀ (Real.exp_pos _).le (by linarith [Real.add_one_le_exp P]) (Real.exp_pos _) ?_
  rw [Real.exp_le_exp,mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)

theorem release (v : ℕ) (d : ℝ) : ∀ᶠ N : ℕ in atTop,
    Expansion.Estimate (T.points 0 (T.zone (L.child r))) (T.re (L.child r))
      (T.bandRow c r (L.child r) γ G E g v - T.finiteRow c r γ ρ G g v N) d := by
  let i := L.child r
  let Q := T.action c r ρ G
  let W := Expansion.weight (T.layer c (Finset.Iic i)+G) (-((v:ℝ)*γ))
  let V := T.re i
  let l' := T.points 0 (T.zone i)
  obtain ⟨x,_⟩ := (eventually_true (f := m)).exists
  have hp : 0 < T.M := (T.common x).1 ▸ (T.D x).fixed.pos
  have hs : Tendsto (fun N : ℕ => (N:ℝ)*(8/T.M)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  have hw : T.Growth i 0 (T.zone i) W := T.charge_growth c H.path.pos
    (fun _ hj _ => Finset.mem_Iic.mp hj) H.inputs.bound _
  let R := fun N u => One.smooth E (T.modulus r) Q g v u -
    fun x => Gevrey.sum (fun a => One.Cutoff.term Q (g v u) a x) N
  have he : ∀ᶠ N : ℕ in atTop, ∀ u ∈ Finset.range (v+1), Expansion.Estimate l' V (W * Q^u * R N u) d := by
    refine (eventually_all_finset _).mpr fun u hu => ?_
    obtain ⟨s,hg⟩ := (((H.path.growth H.rate H.inputs.bound).pow u).mul hw).estimate
    filter_upwards [hs.eventually_ge_atTop (d-s)] with N hN
    exact (hg.mul (H.release_column (Nat.le_of_lt_succ (Finset.mem_range.mp hu)) N)).weaken
      ((T.re_large i 0).eventually_ge_atTop 0) (by linarith)
  filter_upwards [he] with N ht
  have h := Expansion.Estimate.sum ht
  dsimp only [bandRow,finiteRow,One.child,One.row]
  rw [← mul_sub,← Finset.sum_sub_distrib,Finset.mul_sum]
  simp_rw [← mul_sub,← mul_assoc]
  exact h

end OnePassage
end Hilbert16.Flags.Layout.Moving

