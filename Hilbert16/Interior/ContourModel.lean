module

public import Hilbert16.Interior.ContourHol
public import Hilbert16.Interior.ContourStage

@[expose] public section

/-! # Complex equations for additive root and annular passages -/

noncomputable section
open Set Function Filter Topology Metric
namespace Hilbert16.Interior.Contour

abbrev Input (P : Type) (n : ℕ) := P × Amps n × Site

section
variable {P : Type} {m n : ℕ} (C : ℝ) (S : Profile m) (E : Profile n) (up : Bool) (β : Amplitudes n) (i : Leg)

def root : Stage (Input P n) P (Amps n) where
  parameter w := w.1.1
  active w := slow E up w.1.2.2 w.1.2.1 (clock w.1.2.2 (piece C w.1.2.2 i) (side up w.2))
  factor w := sign up (chargeG w.1.2.2 (piece C w.1.2.2 i) (side up w.2))
  damp w := (piece C w.2.2 i).2.1

def annulus : Stage (Input (P × Amps m) n) (P × Amps m) (Amps n) where
  parameter w := (w.1.1.1,slow S true w.1.2.2 w.1.1.2 (clock w.1.2.2 (piece C w.1.2.2 i) w.2))
  active w := fast E β w.1.2.2 (piece C w.1.2.2 i) w.1.2.1 w.2
  factor w := chargeH w.1.2.2 (piece C w.1.2.2 i) w.2
  damp _ := 0

end

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P] {m n : ℕ} {e : Bool} {C : ℝ}
    (E : Profile n) (up : Bool) (i : Leg) {p : P} {r B : ℝ}

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
theorem costG {x : Input P n} (h : Admissible e C x.2.2) :
    let D := root (P:=P) C E up i
    Cost (fun t => ‖D.factor (x,t)‖*‖D.active (x,t)‖) (‖x.2.1‖*slowSum E) := by
  have he := (h.along i).slowSum E up x.2.1
  cases up
  · exact he.reflect.mono le_rfl fun t ht => by simp [root,side,sign,Complex.ofReal_sub]
  exact he

theorem fitsG {x : Input P n} (h : Admissible e C x.2.2)
    (hp : dist x.1 p ≤ r) (ha : ‖x.2.1‖*widthG E ≤ r) (hb : ‖x.2.1‖*slowSum E ≤ B) :
    (root C E up i).Fits p r B x := by
  have hv : AnalyticAt ℂ (fun x : Input P n => x.2.2) x := analyticAt_snd.comp analyticAt_snd
  let y := fun t : Transfer.ODE.Time => (x,Transfer.ODE.clock t)
  have hz t : AnalyticAt ℂ (fun u : Trial (Input P n) => u.1.2.2) (y t) := hv.comp_of_eq analyticAt_fst rfl
  have hu t := analytic_piece (hz t) i h
  have hs t := analytic_side (analyticAt_snd (p:=y t)) up
  refine ⟨analyticAt_fst.comp (analyticAt_snd.comp (analytic_piece hv i h)),(h.speed i).le,
    fun t => ⟨analyticAt_fst.comp analyticAt_fst,hp⟩,fun t => ⟨?_,?_⟩,fun t => ?_,(costG E up i h).mono hb fun _ _ => le_rfl⟩
  · exact analytic_slow (hs t) (hz t) (hu t) (h.along i) (Links.Action.side_time up t.2) (side_real up t)
      E (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)) up
  · change ‖slow E up _ _ (clock _ _ (side up (↑(t:ℝ))))‖ ≤ r
    rw [side_real]
    exact ((h.along i).slow E up _ (Links.Action.side_time up t.2)).trans ha
  have hk := (analytic_charges (hs t) (hz t) (hu t) (h.along i) (Links.Action.side_time up t.2) (side_real up t)).1
  cases up
  · exact hk.neg
  exact hk

variable (S : Profile m) (β : Amplitudes n)

theorem fitsH {x : Input (P × Amps m) n} (h : Admissible e C x.2.2) (hm : Margin E β C ‖q x.2.2‖)
    (hp : dist x.1.1 p ≤ r) (hs : ‖x.1.2‖*widthG S ≤ r) (ha : ‖x.2.1‖*widthH β ≤ r) (hb : ‖x.2.1‖*fastSum E β ≤ B) :
    (annulus C S E β i).Fits (p,0) r B x := by
  let X := Input (P × Amps m) n
  let y := fun t : Transfer.ODE.Time => (x,Transfer.ODE.clock t)
  have hz t : AnalyticAt ℂ (fun u : Trial X => u.1.2.2) (y t) := analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have hu t := analytic_piece (hz t) i h
  have ht t : AnalyticAt ℂ (Prod.snd : Trial X → ℂ) (y t) := analyticAt_snd
  refine ⟨analyticAt_const,le_rfl,fun t => ⟨?_,?_⟩,fun t => ⟨?_,?_⟩,fun t => ?_,
    (h.fastSum E β x.2.1 hm i).mono hb fun _ _ => le_rfl⟩
  · have hj : AnalyticAt ℂ (fun u : Trial X => u.1.1) (y t) := analyticAt_fst.comp analyticAt_fst
    exact (analyticAt_fst.comp hj).prod (analytic_slow (ht t) (hz t) (hu t) (h.along i) t.2 rfl S (analyticAt_snd.comp hj) true)
  · simp only [annulus,Prod.dist_eq,dist_zero_right]
    exact max_le hp (((h.along i).slow S true _ t.2).trans hs)
  · exact analytic_fast (ht t) (hz t) (hu t) (h.along i) t.2 rfl E
      (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)) β
  · exact (h.fast E β _ hm i t.2).trans ha
  exact (analytic_charges (ht t) (hz t) (hu t) (h.along i) t.2 rfl).2

end Hilbert16.Interior.Contour
