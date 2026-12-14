module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Hilbert16.Flags.Primitive

@[expose] public section

/-!
# A Taylor remainder estimate with parameter derivatives

The estimate controls joint jets on the whole unit segment.
The highest Taylor derivative is estimated with exactly the
requested number of further derivatives.
-/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.TrialSegment
open Implicit
variable {ι : Type*} {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : ι → X} {l : Filter ι} {U : ι → ℝ} {k : ℕ} {a : ℝ}

def divided (m : ℕ) (t : ℝ) := t^m / m.factorial

theorem divided_deriv (m : ℕ) (t : ℝ) :
    HasDerivAt (divided (m+1)) (divided m t) t := by
  have he : ((m+1:ℕ) : ℝ) * t^m / (m+1).factorial = divided m t := by
    rw [Nat.factorial_succ,Nat.cast_mul,mul_div_mul_left _ _ (by positivity)]
    rfl
  have ht := ((hasDerivAt_id t).pow (m+1)).div_const ((m+1).factorial : ℝ)
  simp only [Pi.pow_apply,id_eq,Nat.add_sub_cancel,mul_one,he] at ht
  exact ht

variable (H : ℕ → ℝ × X → E)

def poly (N : ℕ) (p : ℝ × X) : E :=
  ∑ j ∈ Finset.range N, divided j p.1 • H j (0,p.2)

def next (n : ℕ) := H (n+1)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem poly_succ (N : ℕ) (p : ℝ × X) :
    poly H (N+1) p = poly H N p + divided N p.1 • H N (0,p.2) :=
  Finset.sum_range_succ _ _

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem poly_zero (N : ℕ) (z : X) : poly H (N+1) (0,z) = H 0 (0,z) := by
  induction N with
  | zero => simp [poly,divided]
  | succ n ih => rw [poly_succ,ih]; simp [divided]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem poly_deriv (N : ℕ) (p : ℝ × X) :
    HasDerivAt (fun t => poly H (N+1) (t,p.2)) (poly (next H) N p) p.1 := by
  induction N with
  | zero => simpa [poly,divided] using hasDerivAt_const p.1 (H 0 (0,p.2))
  | succ N ih =>
    have hh := ih.add ((divided_deriv N p.1).smul_const (H (N+1) (0,p.2)))
    simp only [poly_succ H (N+1),poly_succ (next H) N,next]
    exact hh

theorem smooth_poly (N : ℕ) (hH : ∀ j < N, Smooth l x k (H j)) :
    Smooth l x k (poly H N) := by
  induction N with
  | zero =>
    have he : poly H 0 = fun _ => 0 := by funext p; simp [poly]
    rw [he]
    exact Eventually.of_forall fun _ => contDiffAt_const
  | succ N ih =>
    have hh := (tendsto_section (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)).eventually
      (hH N (Nat.lt_succ_self N))
    have hzero : ∀ᶠ p in zone l, ContDiffAt ℝ k (H N) (0,x p.1) := tendsto_fst.eventually hh
    have he : poly H (N+1) = fun p => poly H N p + divided N p.1 • H N (0,p.2) :=
      funext (poly_succ H N)
    rw [he]
    filter_upwards [ih (fun j hj => hH j (Nat.lt_succ_of_lt hj)),hzero] with i hi hz
    refine hi.add (((contDiffAt_fst.pow N).div_const _).smul ?_)
    exact hz.comp (sample x i) (f := fun p : ℝ × X => (0,p.2))
      (contDiffAt_const.prodMk contDiffAt_snd)

def error (N : ℕ) := H 0 - poly H N

theorem taylor_bound (hU : Tendsto U l atTop) (N : ℕ)
    (hs : ∀ j < N, Smooth l x (k+1) (H j))
    (hd : ∀ j < N, NearEq (zone l) (sample x) (dt (H j)) (H (j+1)))
    (hb : Bounds l U x k a (H N)) : Bounds l U x k a (error H N) := by
  induction N generalizing H with
  | zero =>
    have he : error H 0 = H 0 := by funext p; simp [error,poly]
    rwa [he]
  | succ N ih =>
    have h₀ := hs 0 (Nat.zero_lt_succ _)
    have hp := smooth_poly H (N+1) hs
    have he : Smooth l x (k+1) (error H (N+1)) := by
      filter_upwards [h₀,hp] with p h₁ h₂
      exact h₁.sub h₂
    apply primitive hU he
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun z => by
        simp [cut,error,poly_zero]
    · have hn := ih (next H) (fun j hj => hs _ (Nat.succ_lt_succ hj))
        (fun j hj => hd _ (Nat.succ_lt_succ hj)) hb
      apply JetRate.congr hn
      filter_upwards [h₀.near,he.near,hd 0 (Nat.zero_lt_succ _)] with i hf hg hv
      filter_upwards [hf,hg,hv] with p hf hg hv
      have hu := ((hasDerivAt hf).sub (poly_deriv H N p)).unique (hasDerivAt hg)
      rw [hv] at hu
      exact hu

theorem taylor_endpoint (hU : Tendsto U l atTop) (N : ℕ)
    (hs : ∀ j < N, Smooth l x (k+1) (H j))
    (hd : ∀ j < N, NearEq (zone l) (sample x) (dt (H j)) (H (j+1)))
    (hb : Bounds l U x k a (H N)) :
    JetRate l U x 0 k a (cut 1 (H 0) - cut 1 (poly H N)) :=
  (taylor_bound H hU N hs hd hb).restrict hU ⟨zero_le_one,le_rfl⟩

end Hilbert16.Flags.TrialSegment
