module

public import Hilbert16.Interior.LinkActionSlice
public import Hilbert16.Interior.LinkPacketEval
public import Hilbert16.Interior.LinkFraction
public import Hilbert16.Interior.LinkChoice

@[expose] public section

/-! # Bounded arguments and independent additive clocks -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] {n : ℕ}

def lower : Point Q n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  {toFun := fun x => x.1.2.2.1, map_add' := fun _ _ => rfl,map_smul' := fun _ _ => rfl}

def outer : Point Q n →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  {toFun := fun x => x.1.2.2.2.1, map_add' := fun _ _ => rfl,map_smul' := fun _ _ => rfl}

def L : Point Q n →L[ℝ] ℝ := outer-lower

def ordinary : Point Q n →L[ℝ] Q := (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)

def nearArgs : Point Q n →L[ℝ] Ordinary Q n := LinearMap.toContinuousLinearMap
  {toFun := fun x => (x.1.1,x.1.2.1,x.1.2.2.2.2,x.2),map_add' := fun _ _ => rfl,map_smul' := fun _ _ => rfl}

variable {p : Q} {b e : ℝ} {N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n}

abbrev Keys (C : Elimination.Flagged z) (q : (Fin N → ℝ) →L[ℝ] Point Q n) := Key C q nearArgs (space Q n)

theorem small_args {x : Point Q n} : dist (nearArgs x) (p,0,0) ≤ e ↔
    dist x.1.1 p ≤ e ∧ ‖x.1.2.1‖ ≤ e ∧ |(Y x).2| ≤ e ∧ |x.2| ≤ e := by
  change dist ((x.1.1,x.1.2.1,(Y x).2,x.2) : Ordinary Q n) (p,0,0) ≤ e ↔ _
  simp only [Prod.dist_eq,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_eq_abs]

def Hits (C : Elimination.Flagged z) (q : (Fin N → ℝ) →L[ℝ] Point Q n) (p : Q) (b e : ℝ) :=
  ∀ᶠ i in atTop, let x := hits C q i
    dist (nearArgs x) (p,0,0) ≤ e ∧ b ≤ lower x ∧ 0 ≤ L x

theorem Hits.key (h : Hits C q p b e) : ∃ A : Keys C q, dist A.value (p,0,0) ≤ e := by
  have hi : ∀ᶠ i in atTop, ‖nearArgs (hits C q i)‖ ≤ e + ‖((p,0,0) : Ordinary Q n)‖ :=
    h.mono fun _ h => (norm_le_norm_sub_add _ _).trans (add_le_add_left (by rw [← dist_eq_norm]; exact h.1) _)
  obtain ⟨A⟩ := Links.key C q nearArgs (space Q n) hi
  exact ⟨A,le_of_tendsto ((limit_hits C q A.limit).dist tendsto_const_nhds) (h.mono fun _ h => h.1)⟩

theorem Hits.close (h : Hits C q p b e) {r : ℝ} (he : e < r) :
    ∀ᶠ v in near C (Point Q n), dist (nearArgs (arg C q v)) (p,0,0) ≤ r := by
  obtain ⟨A,ha⟩ := h.key
  exact (A.limit.dist tendsto_const_nhds).eventually_le_const (ha.trans_lt he)

theorem Hits.bounded (h : Hits C q p b e) (hb : 0 ≤ b) (hl : low C q L) (hu : low C q lower) :
    ∃ M, ∀ᶠ i in atTop, ‖hits C q i‖ ≤ M := by
  obtain ⟨a,ha⟩ := hl
  obtain ⟨c,hc⟩ := hu
  let M := max (e+‖p‖) (max c (a+c))
  have he : e ≤ M := (le_add_of_nonneg_right (norm_nonneg _)).trans (le_max_left _ _)
  refine ⟨M,?_⟩
  filter_upwards [h,ha,hc] with i hi ha hc
  let x := hits C q i
  obtain ⟨hp,hx,hy,hz⟩ := small_args.mp hi.1
  have hv : ‖x.1.1‖ ≤ M := (norm_le_norm_sub_add _ _).trans
    ((add_le_add_left (by rw [← dist_eq_norm]; exact hp) _).trans (le_max_left _ _))
  have hw : 0 ≤ lower x := hb.trans hi.2.1
  have hh : 0 ≤ outer x := hw.trans (sub_nonneg.mp hi.2.2)
  have hq : outer x ≤ a+c := (sub_le_iff_le_add.mp ha).trans (add_le_add_right hc _)
  change max (max _ (max _ (max |lower x| (max |outer x| _)))) _ ≤ _
  rw [abs_of_nonneg hw,abs_of_nonneg hh]
  exact max_le (max_le hv (max_le (hx.trans he)
    (max_le (hc.trans ((le_max_left _ _).trans (le_max_right _ _)))
      (max_le (hq.trans ((le_max_right _ _).trans (le_max_right _ _))) (hy.trans he))))) (hz.trans he)

end Hilbert16.Interior.Links.Action

