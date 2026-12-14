module

public import Hilbert16.Reexpansion.Rate

@[expose] public section

/-!
# Reverse Taylor re-expansion with differentiated error (§8.25)

The starting point and the displacement can be functions
of all independent inputs. A finite jet order is requested
before choosing the depth. One growth bound for the leaf
jets along the segment serves all depths.
-/

noncomputable section
open Function Filter Topology
namespace Hilbert16.Reexpansion
open Flags TrialSegment Implicit

variable {X E Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {ι : Type*} {l : Filter ι} {x : ι → X} {U : ι → ℝ}

structure Segment (X E Y : Type) where
  base : X → E
  pivot : X → ℝ
  direction : E
  leaf : E → Y

namespace Segment
variable (S : Segment X E Y)

def path (q : ℝ × X) := S.base q.2 + q.1 • (S.pivot q.2 • S.direction)

def derivative : ℕ → E → Y
  | 0 => S.leaf
  | j+1 => fun y => fderiv ℝ (derivative j) y S.direction

def tower (j : ℕ) (q : ℝ × X) := S.pivot q.2 ^ j • S.derivative j (S.path q)
def goal := cut 1 (S.tower 0)
def approximation (N : ℕ) := cut 1 (poly S.tower N)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem target (y : X) : S.goal y = S.leaf (S.base y + S.pivot y • S.direction) := by
  simp [goal,cut,tower,derivative,path]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem coefficients (N : ℕ) (y : X) :
    S.approximation N y = ∑ j ∈ Finset.range N, (S.pivot y^j / j.factorial) • S.derivative j (S.base y) := by
  simp [approximation,cut,poly,divided,tower,path,smul_smul,div_eq_mul_inv,mul_comm]

variable [CompleteSpace Y]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem analytic_jet (j : ℕ) {v : E} (hf : AnalyticAt ℝ S.leaf v) :
    AnalyticAt ℝ (S.derivative j) v := by
  induction j with
  | zero => exact hf
  | succ j ih => exact ((ContinuousLinearMap.apply ℝ Y S.direction).analyticAt _).comp ih.fderiv

structure Valid (q : ℝ × X) : Prop where
  base : AnalyticAt ℝ S.base q.2
  pivot : AnalyticAt ℝ S.pivot q.2
  leaf : AnalyticAt ℝ S.leaf (S.path q)

variable {S} {q : ℝ × X}

omit [CompleteSpace Y] in
theorem Valid.path (h : S.Valid q) : AnalyticAt ℝ S.path q :=
  (h.base.comp analyticAt_snd).add (analyticAt_fst.smul ((h.pivot.comp analyticAt_snd).smul analyticAt_const))

theorem Valid.tower (h : S.Valid q) (n : ℕ) : AnalyticAt ℝ (S.tower n) q :=
  ((h.pivot.comp analyticAt_snd).pow n).smul ((S.analytic_jet n h.leaf).comp h.path)

theorem Valid.dt (h : S.Valid q) (n : ℕ) : dt (S.tower n) q = S.tower (n+1) q := by
  have hd : HasDerivAt (fun t => S.path (t,q.2)) (S.pivot q.2 • S.direction) q.1 := by
    simpa only [id_eq,one_smul,Segment.path] using
      ((hasDerivAt_id q.1).smul_const (S.pivot q.2 • S.direction)).const_add (S.base q.2)
  have hh := ((S.analytic_jet n h.leaf).differentiableAt.hasFDerivAt.comp_hasDerivAt q.1 hd).const_smul
    (S.pivot q.2 ^ n)
  have he := (TrialSegment.hasDerivAt (h.tower n).differentiableAt).unique hh
  simpa only [Segment.tower,derivative,pow_succ,map_smul,smul_smul] using he

variable [CompleteSpace E]

theorem Valid.near (h : S.Valid q) : ∀ᶠ r in 𝓝 q, S.Valid r := by
  filter_upwards [continuous_snd.continuousAt.eventually h.base.eventually_analyticAt,
    continuous_snd.continuousAt.eventually h.pivot.eventually_analyticAt,
    h.path.continuousAt.eventually h.leaf.eventually_analyticAt] with r hb hp hf
  exact ⟨hb,hp,hf⟩

variable {N k : ℕ} {a b t : ℝ}

theorem estimate (hv : ∀ᶠ i in zone l, S.Valid (sample x i)) (hU : Tendsto U l atTop)
    (hp : JetRate (zone l) (U ∘ Prod.fst) (sample x) t k a (constantAlong S.pivot)) (ht : 0 ≤ t)
    (hf : Bounds l U x k b (S.derivative N ∘ S.path)) :
    JetRate l U x 0 k ((N:ℝ)*a+b-k*t) (S.goal - S.approximation N) :=
  taylor_endpoint S.tower hU N (fun j _ => hv.mono fun _ h => (h.tower j).contDiffAt)
    (fun j _ => hv.mono fun _ h => h.near.mono fun _ hz => hz.dt j)
    (leading_factor (hU.comp tendsto_fst) hp hf ht N)

end Segment
end Hilbert16.Reexpansion
