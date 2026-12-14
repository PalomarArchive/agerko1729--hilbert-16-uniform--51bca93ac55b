module

public import Hilbert16.Transfer.Annular.Fixed
public import Hilbert16.Transfer.Annular.Costs

@[expose] public section

/-! Inverse-height losses disappear in transitions on the
collars of faster scales. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k t : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

variable {H K r C : ℝ} {x : β × ℂ} {N : ℕ}

open Expansion
variable [m.NeBot] {T}

theorem PoleGrowth.lower (hg : T.PoleGrowth j k O G) (hj : j < i)
    (he : ε ∈ Ioc (0:ℝ) 1) (ho : T.points k (T.collar i ε) ≤ T.points k O) :
    Subexponential (T.points k (T.collar i ε)) (T.re i) G := by
  obtain ⟨N,C,hC,K,_,hg⟩ := hg
  intro c hc
  have hw : ε/2 ∈ Ioc (0:ℝ) 1 := ⟨half_pos he.1,by linarith [he.2]⟩
  let δ := (c/2)/(C+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : C*δ ≤ c/2 := by unfold δ; rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; linarith
  have ht := (T.core_order hj hw hd k).filter_mono (T.collar_core i k he)
  have hs := T.collar_zone i k he
  refine ⟨K,?_⟩
  filter_upwards [hg.filter_mono ho,ht,((T.re_large i k).eventually_ge_atTop 0).filter_mono hs,
    T.height_collar i k N he (half_pos hc)] with x hg ht hv hh
  refine (spend_height (norm_nonneg _) hh hg).trans (Real.exp_le_exp.mpr ?_)
  change T.re j x ≤ δ*T.re i x at ht
  linarith only [mul_le_mul_of_nonneg_left ht hC,mul_le_mul_of_nonneg_right hδ hv]

lemma PoleGrowth.rim (hg : T.PoleGrowth (prev i) k (T.rim i) G) (hi : i ≠ 0) :
    ∀ᶠ ε in 𝓝[>] 0, Subexponential (T.points k (T.collar i ε)) (T.V i) G := by
  filter_upwards [TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)] with ε he c hc
  obtain ⟨K,hK⟩ := hg.lower (prev_lt hi) (TestPath.full he) (T.collar_rim hi k he) c hc
  refine ⟨K,?_⟩
  filter_upwards [hK,T.collar_size i k ε] with x hx hv
  have hh : T.re i x ≤ T.V i x := hv.2.2.trans (mul_le_of_le_one_left hv.1 (by linarith [he.2]))
  exact hx.trans (Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hh hc.le]))

end Hilbert16.Flags.Layout.Moving

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε : ℝ}
variable {F : ℂ → ℂ}

lemma outer_poles (hi : i ≠ 0) (hg : D.moving.PoleGrowth (prev i) 0 (D.moving.rim i) (F ∘ Prod.snd)) :
    ∀ᶠ ε in 𝓝[>] 0, Expansion.Subexponential ((D.collarData i).collars.points ε) (D.collarData i).collars.V F := by
  filter_upwards [hg.rim hi] with ε he c hc
  obtain ⟨K,hK⟩ := he c hc
  obtain ⟨x,hx⟩ := (D.moving.fixed hK).exists
  exact ⟨K,hx⟩

end Hilbert16.Flags.Layout.TestPath
