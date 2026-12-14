module

public import Hilbert16.Transfer.Sector.Tail

@[expose] public section

/-! Linearity of primitives and evaluation on exact forms. -/

noncomputable section
namespace Hilbert16.Transfer.Sector
open Set Filter Topology Metric
variable {f g : ℂ → ℂ} {z w v : ℂ} {Ω : Set ℂ} {M a b t x : ℝ}

open ODE

lemma segment_sub (h : ∀ t : Time, AnalyticAt ℂ f (path z v t))
    (k : ∀ t : Time, AnalyticAt ℂ g (path z v t)) :
    segment v (f-g) z = segment v f z - segment v g z := by
  let u := ContinuousMap.const Time z + v • clock
  have he : substitute (f-g) u = substitute f u - substitute g u := by
    ext t
    rw [ContinuousMap.sub_apply,substitute_apply (u := u) (f := f-g) (fun t => ((h t).sub (k t)).continuousAt),
      substitute_apply (u := u) (fun t => (h t).continuousAt),substitute_apply (u := u) (fun t => (k t).continuousAt)]
    rfl
  unfold segment
  rw [he,map_sub,mul_sub]

namespace Decay
variable {W B : ℂ → ℝ} (h : Decay Ω v f W a) (k : Decay Ω v g B b) (hz : z ∈ Ω)
include h k hz

theorem subtract : tail v (f-g) z = tail v f z - tail v g z := by
  have hh (n : ℕ) : strip v (f-g) n z = strip v f n z - strip v g n z :=
    segment_sub (h.regular hz n) (k.regular hz n)
  simp only [tail,hh,(h.strips hz).tsum_sub (k.strips hz)]
  ring

theorem value (hf : ∀ w ∈ Ω, HasDerivAt g (f w) w) : tail v f z = g z := by
  let u (n : ℕ) := g (path z v n)
  have hu : Summable u := (k.geom.summable.mul_left _).of_norm_bounded (fun n => k.cost hz n le_rfl)
  have he (n : ℕ) : strip v f n z = u (n+1)-u n := by
    have hi := segment_FTC (h.regular hz n) fun t => hf _ (h.move _ (h.move _ hz _ (Nat.cast_nonneg _)) _ t.2.1)
    simpa only [strip,u,Nat.cast_add,Nat.cast_one,← path_path,path_one] using hi
  unfold tail
  simp_rw [he]
  rw [((summable_nat_add_iff 1).mpr hu).tsum_sub hu,hu.tsum_eq_zero_add]
  simp [u]

end Decay
end Hilbert16.Transfer.Sector

