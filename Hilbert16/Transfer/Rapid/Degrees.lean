module

public import Hilbert16.Transfer.Rapid.Base

@[expose] public section

/-! Factoring the polynomially rescaled degrees into
clock powers and signed exponential prefactors. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t : Fin (n+1)}

open Moving
variable {q : Fin (n+1)} {a b : ℕ}

open Cluster.Rapid
variable {I' : Type*} {M' : Cluster.Letters I'} {F' : Cluster.Family M' J}
  {C D : ℝ}
open Gevrey Relative
variable {δ : ℝ} {o : Prop} {g : Y → ℂ}


variable (G : ℕ → ℕ → Point n Y → ℂ)
def degreeTerm (j : ℕ) := P.slowWeight j * ∑ m ∈ degrees j, P.W^m*G j m

lemma degree_eq {x : Point n Y} (hx : P.W x ≠ 0) (j : ℕ) :
    Complex.exp (-(P.slowFreq j:ℂ)*x.1 P.s)*P.degreeTerm G j x =
      blend j (fun m => G j m x) (P.baseAt x).1 := by
  rw [degreeTerm,Pi.mul_apply,← mul_assoc,P.weight_damp,Finset.sum_apply,Finset.mul_sum,Cluster.Rapid.blend]
  refine Finset.sum_congr rfl fun m hm => ?_
  change _ = G j m x*amp P.R.ω (P.W x)^j*(P.W x)⁻¹^(2*j-m)
  rw [mul_assoc (G _ _ _),cancel_power hx hm,Pi.mul_apply,Pi.pow_apply,damp,Cluster.Family.Small.damping,← Complex.exp_nat_mul]
  have he : (j:ℂ)*(-(P.R.ω:ℂ)*P.W x) = -((P.R.ω*j:ℝ):ℂ)*P.W x := by push_cast; ring
  rw [he]; ring

variable {P G}

lemma supports_degree [l.NeBot] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] {j : ℕ}
    (h : ∀ m, P.Supports (G j m) (prev P.s).isLt (j=0∧o∧m=0) g) :
    P.Supports (P.degreeTerm G j) P.s.isLt.le (j=0∧o) g := by
  refine P.weighted j ?_
  by_cases hj : j=0
  · subst j
    simpa [degrees] using ((h 0).imp fun (hu : (0:ℕ)=0∧o) => ⟨hu.1,hu.2,rfl⟩)
  have hh (m) : P.Produces (P.W^m*G j m) (prev P.s).isLt :=
    (P.produces_read (P.slow_read.pow m)).mul (h m).produces
  choose D hD using hh
  exact Produces.supports ⟨_,Works.sum _ (fun m _ => hD m)⟩ (fun hv => hj hv.1)

lemma release_degrees {W : Point n Y → ℂ}
    (hp : ∀ {β : Type} {m : Filter β} [m.NeBot] {A B U p : ℝ} (T : L.Moving m A B U p)
      {ord : β × ℂ → Y} {K : Set Y}, T.Inputs bg J K ord → P.SafeBook A →
      ∀ {edge : Filter (β × ℂ)}, T.Border P.s edge → ∀ N : ℕ, 0 < N → ∃ C : ℝ, ∀ᶠ x in edge,
      ‖T.eval ord W x-∑ j ∈ Finset.range N, blend j (fun b => T.eval ord (G j b) x) (P.baseAt (T.point ord x)).1‖ ≤
        C*Real.exp (-(N:ℝ)*(P.R.ω*(T.eval ord P.W x).re)/4)) :
    P.Releases P.slows (P.degreeTerm G) P.s W := by
  intro d
  have hg := (tendsto_natCast_atTop_atTop.atTop_mul_const P.R.pos).atTop_mul_const P.slow
  obtain ⟨N,hN,hv⟩ := ((eventually_gt_atTop 0).and (hg.eventually_gt_atTop (8*|d|))).exists
  change 8*|d| < P.slowFreq N at hv
  refine ⟨Finset.range N,P.slow_range (by linarith [le_abs_self d,abs_nonneg d]),?_⟩
  intro β m _ A B U p T ord K h hs edge he
  obtain ⟨C,hC⟩ := hp T h hs he N hN
  refine ⟨C,?_⟩
  filter_upwards [hC,(slow_lower h hs.1 le_rfl).filter_mono he.annulus,
    ((T.re_large P.s 0).eventually_gt_atTop 0).filter_mono he.zone] with x hx hl hr
  have hh : T.eval ord P.W x ≠ 0 := by intro hh; simp [hh] at hl; linarith [mul_pos (half_pos P.slow) hr]
  have he (j : ℕ) : (Expansion.weight (T.Z P.s) (-P.slows.rate j)*T.eval ord (P.degreeTerm G j)) x =
      blend j (fun b => T.eval ord (G j b) x) (P.baseAt (T.point ord x)).1 := by
    rw [Pi.mul_apply,Expansion.weight,Complex.ofReal_neg]
    exact P.degree_eq G hh j
  simp only [Pi.sub_apply,Finset.sum_apply,he]
  refine hx.trans ((mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp C] : C ≤ Real.exp C) (Real.exp_pos _).le).trans ?_)
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold slowFreq at hv
  linarith only [mul_le_mul_of_nonneg_left hl (mul_nonneg (Nat.cast_nonneg N) P.R.pos.le),
    mul_le_mul_of_nonneg_right hv.le hr.le,mul_le_mul_of_nonneg_right (le_abs_self d) hr.le]

end SmallSlope
end Hilbert16.Flags.Layout
