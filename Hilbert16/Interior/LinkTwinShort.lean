module

public import Hilbert16.Interior.LinkTwinKey

@[expose] public section

/-! # Subintervals of a two-clock annulus with bounded second clock -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior
open Dulac TwoClock

namespace TwoClock.Rates
variable {k : ℕ} (T : Rates k)

def cut (a : Amplitudes k) (v : Plane) (u d : ℝ) (i : Fin k) :=
  T.val a v (if T.left i then u else u+d) i

theorem val_cut (a : Amplitudes k) (v : Plane) (u d t : ℝ) :
    T.val (T.cut a v u d) (d*v.1,d*v.2) t = T.val a v (u+d*t) := by
  funext i
  simp only [val,cut,layer,speed,mul_assoc,← Real.exp_add]
  cases T.left i <;> simp only [side,Bool.false_eq_true,↓reduceIte] <;> congr 2 <;> ring

theorem bound_cut {a : Amplitudes k} {v : Plane} {u d b : ℝ} (hu : u ∈ Time) (hd : u+d ∈ Time)
    (h : ∀ t ∈ Time, ‖T.val a v t‖ ≤ b) : ‖T.cut a v u d‖ ≤ b := by
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (h _ hu))).mpr fun i => ?_
  have hi : (if T.left i then u else u+d) ∈ Time := by split <;> assumption
  exact (norm_le_pi_norm (T.val a v _) i).trans (h _ hi)

@[simp] theorem val_zero (v : Plane) (t : ℝ) : T.val 0 v t = 0 := by ext; simp [val]

theorem ignore (he : ∀ i, T.α i = 0) (a : Amplitudes k) (L W t : ℝ) :
    T.val a (0,W) t = T.val a (L,W) t := by ext; simp [val,speed,he]

def primary (h : ∀ i, 0 < T.α i) : Profile k := ⟨T.left,T.α,h⟩

theorem product (h : ∀ i, 0 < T.α i) (a : Amplitudes k) (L W t : ℝ) :
    T.val ((T.primary h).val a L t) (0,W) t = T.val a (L,W) t := by
  funext i
  simp only [val,primary,Profile.val,speed,layer,mul_assoc,← Real.exp_add]
  congr 2
  ring

end TwoClock.Rates
namespace Links.Twin
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {m n : ℕ} {D : Cone m n} (U : Units D) (f : Arg Q m n → ℝ) (p : Q)

def kernel (D : Cone m n) (x : Phase (Relax.Coord Q m) n) :=
  let w := (0,x.1.1.2.2)
  f ((x.1.1.1,D.slow.val x.1.1.2.1 w x.1.2),D.fast.val x.2.1 w x.1.2,x.2.2)

def primary (h : Enough U 0) := D.fast.primary fun i => (D.positive i).trans_le (first U h i)

abbrev Short (h : Enough U 0) := Passage (Relax.space Q m) (primary U h) (kernel f D) (p,0,0)

theorem short (hf : AnalyticAt ℝ f ((p,0),0,0)) (h : Enough U 0) : Nonempty (Short U f p h) := by
  refine passage _ (fun i => (U.fast i).1) (fun t _ => ?_)
  let x : Phase (Relax.Coord Q m) n := (((p,0,0),t),0,0)
  have hp : AnalyticAt ℝ (fun w : Phase (Relax.Coord Q m) n => w.1.1) x := analyticAt_fst.comp analyticAt_fst
  have ha := analyticAt_snd.comp hp
  have hv : AnalyticAt ℝ (fun w : Phase (Relax.Coord Q m) n => ((0:ℝ),w.1.1.2.2)) x :=
    analyticAt_const.prod (analyticAt_snd.comp ha)
  have ht : AnalyticAt ℝ (fun w : Phase (Relax.Coord Q m) n => w.1.2) x := analyticAt_snd.comp analyticAt_fst
  refine hf.comp_of_eq (((analyticAt_fst.comp hp).prod (D.slow.analytic_val (analyticAt_fst.comp ha) hv ht)).prod
    ((D.fast.analytic_val (analyticAt_fst.comp analyticAt_snd) hv ht).prod (analyticAt_snd.comp analyticAt_snd))) ?_
  simp

end Links.Twin
end Hilbert16.Interior
