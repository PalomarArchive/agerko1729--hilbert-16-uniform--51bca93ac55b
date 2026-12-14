module

public import Hilbert16.Realization.Moving.Passage
public import Hilbert16.Realization.Moving.Regular

@[expose] public section

/-! The ray flatness of the individual paths has no common rate.
The collar smallness proved from it does have a common rate. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

open Defects

lemma target_large (hi : i ≠ 0) (k O) :
    Tendsto (fun x : β × ℂ => L.targetWeight (T.a x.1) (T.b x.1) i x.2.re) (T.points k O) atTop := by
  have h := (Real.tendsto_exp_atTop.comp ((T.gap_large (prev_lt hi) k O).atTop_div_const two_pos)).atTop_div_const
    (by norm_num : (0:ℝ)<16)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [T.here k O] with x hx
  let D := (T.D x.1).along i hi
  have hu := (T.back _ _).le.trans hx.2
  have hh := D.track.g.exp_weight hu
  rw [Rate.weight,D.track.speed hu] at hh
  exact (div_le_iff₀ (by norm_num)).mpr (hh.trans_eq (mul_comm _ _))

lemma size (hi : i ≠ 0) (k) (K C ε : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in m, TestPath.Size (L := L) (a := T.a x) (b := T.b x) T.M K r C ε i (T.stage k x) := by
  let V : β → Set ℂ := fun _ => univ
  let F := 100*(C+1)
  have h₀ := (Real.tendsto_exp_atTop.comp (T.stage_large (prev i) k)).eventually_ge_atTop 32768
  have h₁ := T.every.mp ((T.val_large i k V).eventually_ge_atTop 64)
  have h₂ := T.every.mp ((T.val_large (prev i) k V).eventually_ge_atTop (32*ε))
  have h₃ := T.every.mp (((T.target_large hi k V).const_mul_atTop (TestPath.multiple_pos T.M K hr)).eventually_ge_atTop F)
  have h₄ := T.every.mp ((Real.tendsto_exp_atTop.comp ((T.gap_large (prev_lt hi) k V).const_mul_atTop
    (exponent_pos T.M (1/64) (1/8)))).eventually_ge_atTop F)
  have h₅ := T.every.mp ((Real.tendsto_exp_atTop.comp ((T.val_large i k V).const_mul_atTop
    (Passage.fixed_pos T.M))).eventually_ge_atTop 1024)
  filter_upwards [h₀,h₁,h₂,h₃,h₄,h₅] with x h₀ h₁ h₂ h₃ h₄ h₅
  exact ⟨h₀,fun u hu => h₁ u (mem_univ _) hu,fun u hu => h₂ u (mem_univ _) hu,
    fun u hu => h₃ u (mem_univ _) hu,fun u hu => h₄ u (mem_univ _) hu,fun u hu => h₅ u (mem_univ _) hu⟩

def Flat (i : Fin (n+1)) (G : β × ℂ → ℂ) :=
  ∀ᶠ x in m, Maximum.FlatRay (sectionAt x G) ((T.D x).scale i)

variable {T} [m.NeBot]

theorem Regular.decays (hg : T.Regular (prev i) k (T.zone (prev i)) G) (hi : i ≠ 0) (hf : T.Flat (prev i) G) :
    Expansion.Decays (T.points (k+2) (T.sector i)) (T.V i) G := by
  obtain ⟨C,hC,X,_,hG⟩ := hg.growth
  obtain ⟨ε,he,s,hs,ht⟩ := hg.costs
  let r := s/2
  have hr : 0 < r := half_pos hs
  obtain ⟨K,hK,Q⟩ := T.request he.1 (2*extent T.M)
  have hcomp := T.compare hi he Q (by norm_num : (0:ℝ)<1/64) (by norm_num : (0:ℝ)<1/8)
    (show 0 ≤ TestPath.steep T.M from (mul_pos (by norm_num) (extent_pos _)).le) hr (le_refl 0)
  let R := TestPath.decayRate T.M K r
  let W := TestPath.prefactor B C X r
  have h₀ : ∀ᶠ x in m, 0 < R ∧ ∀ z ∈ T.sector i x, T.stage (k+2) x ≤ z.re →
      ‖G (x,z)‖ ≤ Real.exp (W - R*T.V i (x,z)) := by
    filter_upwards [T.adjusted hi he 0,T.size hi k K C ε hr,hcomp,hf,T.every.mp hg.smooth,
      T.every.mp hG,T.every.mp ht] with x ha hsize hcomp hf hm hG ht
    let t := T.term (prev i) ε s (delta G) x
    have hbound (z) (hz : z ∈ T.zone (prev i) x) (hu : T.stage k x ≤ z.re) :
        ContDiffAt ℝ 1 (sectionAt x G) z ∧ ‖G (x,z)‖ ≤ Real.exp (C*(T.Z (prev i) (x,z)).re+X) ∧
          ‖delta G (x,z)‖ ≤ t.bound (2*r) z ∧ (z ∈ t.support → (T.D x).Allowed (prev i) ε z (t.cost z)) := by
      have hh := ht z hz hu
      rw [show 2*r=s by unfold r; ring]
      exact ⟨hm z hz hu,hG z hz hu,T.term_bound hh,fun h => (T.term_mem hh h).1⟩
    obtain ⟨h₁,h₂⟩ := (T.D x).uniform_decay hi (T.common x).1 (T.back 0 x).le (T.stage_mono (Nat.zero_le k) x)
      Q hK ha hC hr t hf hsize hbound hcomp
    refine ⟨h₁,fun z hz hu => h₂ z hz ?_⟩
    rw [show k+2=(k+1)+1 by omega,T.shift,T.shift] at hu
    linarith
  obtain ⟨_,hr,_⟩ := h₀.exists
  exact ⟨R,hr,W,T.every.mpr (h₀.mono fun _ h => h.2)⟩

theorem Regular.small (hg : T.Regular (prev i) k (T.zone (prev i)) G) (hi : i ≠ 0) (hf : T.Flat (prev i) G) :
    (T.collars i (k+2)).small G := by
  obtain ⟨c,hc,K,h⟩ := hg.decays hi hf
  refine ⟨c,hc,Eventually.of_forall fun ε => ⟨K,h.filter_mono (T.points_le le_rfl ?_)⟩⟩
  filter_upwards [T.here _ _] with x hx
  exact ⟨(T.back _ _).le.trans hx.2,hx.1.1,hx.1.2.1⟩

end Hilbert16.Flags.Layout.Moving
