module

public import Hilbert16.Flags.LayerRoot
public import Hilbert16.Flags.StageSelection

@[expose] public section

/-! Reflection of the Taylor predictor and the nearest
implicit branch. Only uniqueness inside its local disc is used. -/

noncomputable section
open Filter Function Set Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags

theorem nearestZero.reflect {s t : ℂ → ℂ} {r : ℝ} (hz : ‖nearestZero s‖ ≤ r) (he : s (nearestZero s) = 0)
    (hu : ∀ v,‖v‖ ≤ r → s v = 0 → v = nearestZero s)
    (hr : ∀ v,‖v‖ ≤ r → t (conj v) = conj (s v)) : nearestZero t = conj (nearestZero s) := by
  refine nearestZero_eq (r:=r) (by rwa [norm_conj]) (by rw [hr _ hz,he,map_zero]) ?_
  intro v hv hh
  have hv' : ‖conj v‖ ≤ r := by rwa [norm_conj]
  have hj := hr _ hv'
  rw [conj_conj,hh] at hj
  have hu := hu _ hv' (by simpa using congrArg conj hj.symm)
  rw [← hu,conj_conj]

namespace BandRoot
variable {H : ℂ × ℂ → ℂ} {d : ℕ} {z : ℂ}

lemma seed_reflect (h : AnalyticAt ℝ (along H) z.re) : seed H d (conj z) = conj (seed H d z) := by
  have ht (k : ℕ) : conj (iteratedDeriv k (along H) z.re) = iteratedDeriv k (along H) z.re := by
    apply conj_eq_iff_im.mpr
    have he : iteratedDeriv k (imCLM ∘ along H) z.re = (iteratedDeriv k (along H) z.re).im := by
      rw [iteratedDeriv_eq_iteratedFDeriv,imCLM.iteratedFDeriv_comp_left (h.contDiffAt (n:=k)) le_rfl]
      rfl
    rw [← he,show imCLM ∘ along H = 0 by funext t;rfl]
    simp
  rw [seed,seed,map_add,map_sum,conj_re,conj_im,show conj (along H z.re) = along H z.re from conj_ofReal _]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  simp only [TrialSegment.divided,real_smul,map_mul,conj_ofReal,map_pow,conj_I,ht]
  simp only [ofReal_div,ofReal_pow,ofReal_neg]
  rw [neg_pow,neg_pow Complex.I]
  ring

end BandRoot

namespace Layout
open Complexify Transfer
variable {α ι : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  (bg : Fin (n+1) → (ι→ℂ) → ℂ) (a : α) {z : ℂ} {t : ι→ℂ}

def mirrorSample (x : Point n (ι→ℂ)) : Point n (ι→ℂ) := (conj ∘ x.1,conj ∘ x.2)

def RealLayers (U : Tree n (ι→ℂ) (n+1)) (y : ι→ℝ) :=
  ∀ᶠ t in 𝓝 (lift y),∀ u i,U.centerRow i (mirrorSample (u,t)) = conj (U.centerRow i (u,t))

lemma joint_mirror (hs : ∀ j,L.dep j → bg j (conj ∘ t) = conj (bg j t)) :
    L.jointPoint bg a (conj z,conj ∘ t) = mirrorSample (L.jointPoint bg a (z,t)) := by
  let b := fun j (_:ℂ) => bg j t
  let c := fun j (_:ℂ) => bg j (conj ∘ t)
  have hd (i) : L.path a c i (conj z) = conj (L.path a b i z) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      rw [L.path_rule a c,L.path_rule a b,← L.rule_conj]
      exact L.rule_congr (hs _) (fun j hj _ => ih j hj)
  refine Prod.ext (funext fun i => ?_) rfl
  change Complex.exp (L.jointPath a bg i _) = conj (Complex.exp (L.jointPath a bg i _))
  change Complex.exp (L.path a c i (conj z)) = conj (Complex.exp (L.path a b i z))
  rw [hd,Complex.exp_conj]

lemma move_reflect (q : ι→ℂ) (w : ι→ℝ) (s : ℂ) :
    (conj ∘ q)+(conj s) • lift w = conj ∘ (q+s • lift w) := by
  ext j;simp [Complexify.lift]

end Layout
end Hilbert16.Flags


