module

public import Hilbert16.Flags.Drifting.Adjust
public import Hilbert16.Flags.Drifting.Proxy

@[expose] public section

/-! Slab adjustment and all the moving-test data for a
single scale. -/

noncomputable section
open Filter Function Set Topology
namespace Hilbert16.Flags.Layout
open CauchyGreen
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {i : Fin (n+1)} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p q r K M W : ℝ}

def ProxyCost (B M K : ℝ) : Prop :=
  Maximum.correctionConstant*K*Real.exp (B+1)*(1+2*(extent M+1)) ≤ 1/2

lemma choose_cost (B M : ℝ) : ∃ K > 0,AdjustmentCost B K ∧ ProxyCost B M K := by
  let s := (2+1/Real.pi)*2*Real.exp (B+1)
  let t := Maximum.correctionConstant*Real.exp (B+1)*(1+2*(extent M+1))
  let v := max 1 (max s t)
  have hv : 0 < v := lt_max_of_lt_left zero_lt_one
  let K := 1/(4*v)
  have hp : 0 < K := by unfold K; positivity
  have hh : v*K = 1/4 := by unfold K; field_simp
  have h (x) (hx : x ≤ v) := (mul_le_mul_of_nonneg_right hx hp.le).trans_eq hh
  refine ⟨K,hp,?_,?_⟩
  · unfold AdjustmentCost
    calc
      _ = s*K := by unfold s; ring
      _ ≤ _ := h _ ((le_max_left ..).trans (le_max_right ..))
  unfold ProxyCost
  calc
    _ = t*K := by unfold t; ring
    _ ≤ _ := (h _ ((le_max_right ..).trans (le_max_right ..))).trans (by norm_num)

lemma Shield.motion {P : Fin (n+1) → Band}
    (h : ∀ i,L.Shield a b A B U p q r K i) (hP : ∀ i,L.DriftBand a b i A B p q (P i))
    (hv : ∀ i z, z ∈ L.angularStrip a b i (B+1) W → L.WideBounds a b i K z)
    (hW : max 2 (extent M+1) ≤ W) (hK : 0 ≤ K) (hc : ProxyCost B M K)
    (hq : q ∈ Icc 2 U) (hr : r ∈ Icc (0:ℝ) 1) (i : Fin (n+1)) :
    L.MotionData a b M A B U p (P i) (P (prev i)) i (r/2) := by
  have hg j := (h j).inner
  have hD j u (hu : -(B+1) ≤ u) := (hg j).large hu
  obtain ⟨hw,hw'⟩ := max_le_iff.mp hW
  have hm j {C : ℝ} (hc : C ≤ W) (z : ℂ) (hu : -(B+1) ≤ z.re)
      (hh : |z.im| ≤ C/L.rate a b j z.re) : L.WideBounds a b j K z :=
    hv j z ⟨hu,hh.trans (div_le_div_of_nonneg_right hc (by linarith [hD j _ hu]))⟩
  refine ⟨(hg i).shape,(hP i).sector,?_,?_,fun z hz => ⟨q,hq,(hP i).buffer z hz⟩,
    ⟨div_nonneg hr.1 (by norm_num),(half_le_self hr.1).trans hr.2⟩,
    fun hr z hz => (h i).defect (by linarith) z ((hP i).sector z hz) ((hP i).buffer z hz)⟩
  · rw [(hP _).outer]
    refine slab_of_defect (extent_pos M) hK hc (fun u hu => ((hg _).shape.at_height hu).turn.rate)
      ?_ (fun u hu => ⟨by linarith [hD i u hu],((hg i).rate u hu).continuousAt⟩) ?_ ?_
    · intro z hu hz
      have hp := ((hg (prev i)).shape.at_height hu).turn.rate
      have he := (hm (prev i) hw z (by linarith) ((le_div_iff₀ hp).mpr (by linarith))).imag
      have ht := abs_sub_abs_le_abs_sub (L.path a b (prev i) z).im (z.im*L.rate a b (prev i) z.re)
      rw [abs_mul,abs_of_pos hp] at ht
      linarith
    · intro z hz
      have he := hm i hw' z hz.1 hz.2
      exact ⟨he.smooth.of_le (by norm_num),he.defect⟩
    intro z hz
    have he := hm i (show extent M ≤ W by linarith) z (by linarith [hz.1]) hz.2
    exact ⟨by linarith [he.real],by linarith [he.imag]⟩
  intro z hz v he
  have ht := (fderiv ℝ (L.path a b i) z).le_opNorm v
  rw [he,mul_one] at ht
  exact ht.trans (hm i hw z (by linarith [hz.1]) hz.2).slope

end Hilbert16.Flags.Layout
