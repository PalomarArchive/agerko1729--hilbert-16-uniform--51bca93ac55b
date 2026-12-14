module

public import Hilbert16.Interior.LinkActionSlots

@[expose] public section

/-! # Finite relative span for additive transfers -/

noncomputable section
open Set Filter Function Topology Metric
namespace Hilbert16.Interior.Links.Action
open Dulac
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    {n m N : ℕ} {z : ℕ → Fin N → ℝ} {C : Elimination.Flagged z}
    {q : (Fin N → ℝ) →L[ℝ] Point Q n} {p : Q} {b e r : ℝ}
    {F : Additive.Input Q n × Plane → ℝ} {H : Input Q n × Plane → ℝ} {v : Point Q n → ℝ → ℝ}

theorem read_slices (A : Keys C q) {ε : ℝ} (hε : 0 < ε)
    (hy : Packet C q plane Y) (hh : ∀ᶠ w in near C (Point Q n), Path F H v r (arg C q w))
    (hv : ∀ u d, 0 < d → u ∈ Time → u+d ∈ Time →
      (∀ᶠ w in near C (Point Q n), d*(Y (arg C q w)).1 ≤ ε) →
      Step C q (fun x => v x u) → Step C q (fun x => v x (u+d))) :
    Displaced C q (endpoint F) := by
  obtain ⟨_,_,c,_,_,_,_,hc⟩ := hy.center isClosed_univ (.of_forall fun _ => mem_univ _)
  have hs : Step C q (fun x => v x 0) := A.initial.congr (hh.mono fun _ h => h.normalized.1.symm)
  have ht : Step C q (fun x => v x 1) := Relax.walk (R := fun t => Step C q (fun x => v x t))
    (b := c.1) hε hs (fun u d hd h₀ h₁ he => hv u d hd h₀ h₁ ((hc.fst_nhds.const_mul d).eventually_le_const he))
  have he : Step C q (endpoint F) := ht.congr (hh.mono fun _ h => h.finish)
  exact he.done (hh.mono fun _ h => analytic_endpoint h.valid)

set_option maxHeartbeats 600000 in
theorem Hits.relative (h : Hits C q p b e) (hr : e < r) (hs : r < 1/2)
    (T : Bridge.Clock C (lower ∘ q ∘ C.back)) (S : Bridge.Clock C (L ∘ q ∘ C.back))
    (hl : S.r ≤ T.r) : Relative C q Y r := by
  obtain ⟨A,_⟩ := h.key
  have hp : Step C q (fun x => L x/lower x) := Links.fraction (q := q) lower T L S hl
  refine ⟨hs,A.ratio hp,?_⟩
  filter_upwards [h.close hr,(high C q L S).eventually_ge_atTop 0,(high C q lower T).eventually_ge_atTop 0] with w h hL hT
  exact ⟨div_nonneg hL hT,(small_args.mp h).2.2.1⟩

theorem finiteG {E : Profile n} {up : Bool} {f : KernelArg Q n → ℝ} (H : LawG E up f p)
    (h : Hits C q p b e) (he : e < r) (hr : r ≤ H.ε) (hy : Relative C q Y r)
    (T : Bridge.Clock C (L ∘ q ∘ C.back)) (hh : ∀ᶠ w in near C (Point Q n), GoodG E up f r (arg C q w)) :
    Displaced C q (endpoint ((Additive.kernel E up).field f)) := by
  obtain ⟨A,_⟩ := h.key
  refine read_slices A H.pos hy.packet (hh.mono fun _ h => h.path) ?_
  intro u d hd hu hv hy' hz
  have ha := (A.stageG E up hy hu hv).prod hz.packet
  let v : Point Q n →L[ℝ] ℝ := d • L
  have hv' : Bridge.Clock C (v ∘ q ∘ C.back) := T.scale hd
  refine ha.signal v hv' (Links.slow H.D) (S := closedBall ((p,0,0),0) H.ε)
    isClosed_closedBall (fun y hy => isOpen_ball.mem_nhds (H.inside y hy)) ?_
  filter_upwards [hh,(high C q v hv').eventually_gt_atTop H.D.far,hy',h.close he] with x h hv' hy' hq
  have he := small_args.mp hq
  exact stageG E up f H h hr hu hd.le hv hv' (he.1.trans hr) hy' (he.2.2.1.trans hr)

variable {q : (Fin N → ℝ) →L[ℝ] Wide Q m n}

theorem finiteH {S : Profile m} {E : Profile n} {β : Amplitudes n} {f : KernelArg (Q × Amplitudes m) n → ℝ}
    (H : LawH S E β f p) (h : Hits C q (p,0) b e) (he : e < r) (hr : r ≤ H.ε) (hy : Relative C q Y r)
    (T : Bridge.Clock C (L ∘ q ∘ C.back)) (hh : ∀ᶠ w in near C (Wide Q m n), GoodH S E β f r (arg C q w)) :
    Displaced C q (endpoint ((Additive.Annulus.kernel S E β).field f)) := by
  obtain ⟨A,_⟩ := h.key
  refine read_slices A H.pos hy.packet (hh.mono fun _ h => h.path) ?_
  intro u d hd hu hv hy' hz
  have ha := A.stageH S E β hy T hu hv hz
  let v : Wide Q m n →L[ℝ] ℝ := H.grid.s • (d • L)
  have hv' : Bridge.Clock C (v ∘ q ∘ C.back) := (T.scale hd).scale H.grid.pos
  refine ha.signal v hv' (Links.layer H.D) (S := closedBall ((p,0,0),0,0) H.ε)
    isClosed_closedBall (fun y hy => isOpen_ball.mem_nhds (H.inside y hy)) ?_
  filter_upwards [hh,((high C q L T).const_mul_atTop hd).eventually_gt_atTop H.threshold,hy',h.close he]
    with x h hv' hy' hq
  obtain ⟨hp,_,hs,_⟩ := small_args.mp hq
  rw [Prod.dist_eq] at hp
  exact stageH S E β f H h hr hu hd.le hv hv' ((le_of_max_le_left hp).trans hr) hy' (hs.trans hr)

end Hilbert16.Interior.Links.Action
