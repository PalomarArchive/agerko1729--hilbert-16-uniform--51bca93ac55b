module

public import Hilbert16.Flags.Freezing.SinceTree

@[expose] public section

/-! Analytic changes of the ordinary arguments preserve the frozen
jet bounds. The inner positive-order jets are uniformly bounded
independently of the active scales. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N q : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M A B U p e : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedSpace ℝ X]
  {g : X → Y} {V : Set X} {v : Point n X} {H : ℝ} {k : ℕ}

def RowFormula.mapOrd (g : X → Y) (S : RowFormula n Y) : RowFormula n X :=
  ⟨S.live ∘ Prod.map id g,fun z => S.frozen (Prod.map id g z) ∘ Prod.map id g⟩

omit [NormedSpace ℂ X] [NormedSpace ℝ X] [NormedSpace ℂ Y] [NormedSpace ℝ Y] in
lemma RowFormula.Stationary.mapOrd (h : S.Stationary) (g : X → Y) : (S.mapOrd g).Stationary := by
  intro z y
  exact congrArg (fun f => f ∘ Prod.map id g) ((h z (g y)).trans (h z (g 0)).symm)

omit [NormedSpace ℝ X] [NormedSpace ℝ Y] in
lemma jetSize.map_hol (h : AnalyticAt ℂ g v.2) : AnalyticAt ℂ (Prod.map id g) v :=
  analyticAt_fst.prod (h.comp_of_eq analyticAt_snd rfl)

variable [CompleteSpace Y]

lemma jetSize.map_shift (h : AnalyticAt ℂ g v.2) (hk : 1 ≤ k) :
    iteratedFDeriv ℝ k (Prod.map id g) v = iteratedFDeriv ℝ k (Prod.map id g) ((0,v.2) : Point n X) := by
  let P := (Prod.map id g : Point n X → Point n Y)
  let a : Point n X := (0,v.2)
  let b : Point n X := (v.1,0)
  let c : Point n Y := (v.1,0)
  have ht := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := P) k b a
  have hp : (fun w => P (w+b)) = P + fun _ => c := by funext w; simp [P,b,c,Prod.map]
  have ha : a+b=v := by simp [a,b]
  have hd : ContDiffAt ℝ k P a := (map_hol (v := a) h).restrictScalars.contDiffAt
  rw [ha,hp,iteratedFDeriv_add_apply hd contDiffAt_const,iteratedFDeriv_const_of_ne (by omega),Pi.zero_apply,add_zero] at ht
  exact ht.symm

lemma jetSize.map_bound (hg : AnalyticOnNhd ℂ g V) (hc : IsCompact V) (n N : ℕ) :
    ∃ H ≥ 1, ∀ v : Point n X,v.2 ∈ V → ∀ k,1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k (Prod.map id g) v‖ ≤ H^k := by
  let P := (Prod.map id g : Point n X → Point n Y)
  have ht (k : ℕ) : ContinuousOn (fun x => iteratedFDeriv ℝ k P (0,x)) V := by
    intro x hx
    have hh : ContDiffAt ℝ k P (0,x) := (map_hol (v := (0,x)) (hg _ hx)).restrictScalars.contDiffAt
    exact ((hh.continuousAt_iteratedFDeriv le_rfl).comp_of_eq (continuousAt_const.prodMk continuousAt_id) rfl).continuousWithinAt
  choose K hK using fun k => hc.exists_bound_of_continuousOn (ht k)
  let H := 1+∑ k ∈ Finset.range (N+1),|K k|
  have hH : 1 ≤ H := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨H,hH,fun v hv k hk hk' => ?_⟩
  rw [map_shift (hg _ hv) hk]
  have hb : |K k| ≤ H := (Finset.single_le_sum (f := fun j => |K j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk'))).trans (le_add_of_nonneg_left zero_le_one)
  exact (((hK k _ hv).trans (le_abs_self _)).trans hb).trans (by simpa using pow_le_pow_right₀ hH hk)

omit [NormedSpace ℂ X] [NormedSpace ℂ Y] [CompleteSpace Y] in
lemma jetSize.pull {Q : Point n X → Point n Y} (hQ : ContDiffAt ℝ N Q v) (hF : ContDiffAt ℝ N F (Q v))
    (hH : 1 ≤ H) (hb : ∀ k,1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k Q v‖ ≤ H^k) :
    jetSize N (F ∘ Q) v ≤ ((N+1)*N.factorial*H^N)*jetSize N F (Q v) := by
  let B := jetSize N F (Q v)
  have hh : 0 ≤ B := nonneg _ _ _
  rw [show ((N+1)*N.factorial*H^N)*jetSize N F (Q v) = (N+1)*(N.factorial*B*H^N) by unfold B;ring]
  refine bound fun k hk => ?_
  have ha := Gevrey.jet_comp hQ hF hk (fun j hj hj' => hb j hj (hj'.trans hk)) (fun j hj => single _ _ (hj.trans hk))
  refine ha.trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hk)) hh)
    (pow_le_pow_right₀ hH hk) (by positivity) (by positivity)

set_option maxHeartbeats 600000 in
lemma FrozenAt.mapOrd {a : ℂ} (h : L.FrozenAt bg i F S N r (jetPrice i v a C) (Prod.map id g v))
    (hg : AnalyticAt ℂ g v.2) (hH : 1 ≤ H)
    (hb : ∀ k,1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k (Prod.map id g) (lowerPoint i v)‖ ≤ H^k)
    (hm : L.Compensation i v (r/2) (jetPrice i v a (|C|+|(N+1)*N.factorial*H^N|))) :
    L.FrozenAt (fun j => bg j ∘ g) i (F ∘ Prod.map id g) (S.mapOrd g) N (r/2)
      (jetPrice i v a (|C|+|(N+1)*N.factorial*H^N|)) v := by
  let Q := (Prod.map id g : Point n X → Point n Y)
  let x := lowerPoint i v
  let W := (N+1)*N.factorial*H^N
  let b := 1+(v.1 i).re+costHeight i a
  have hv : 1 ≤ b := by unfold b;linarith [hm.nonneg,costHeight_nonneg i a]
  have hQ : AnalyticAt ℂ Q x := jetSize.map_hol hg
  have hs : ContDiffAt ℝ N Q x := hQ.restrictScalars.contDiffAt
  have ht : 0 ≤ W := by unfold W;positivity
  have hW := jet_const_cost hv W
  have hg' : jetSize N S.live (Q x) ≤ Real.exp (C*b) := by
    have hx := h.growth
    change jetSize N S.live (Q x) ≤ Real.exp (jetPrice i v a C*(1+(v.1 i).re)) at hx
    rwa [jetPrice_mul hm.nonneg] at hx
  have he : Real.exp (|W| * b)*Real.exp (|C| * b) =
      Real.exp (jetPrice i v a (|C|+|W|)*(1+(v.1 i).re)) := by
    rw [jetPrice_mul hm.nonneg,add_mul,Real.exp_add,mul_comm]
  refine ⟨?_,ContDiffAt.comp (f := Q) x h.smooth hs,h.hol.comp_of_eq hQ rfl,h.agrees,?_,?_⟩
  · filter_upwards [hQ.continuousAt.eventually h.reads] with w hw z hz he
    exact hw (Q z) hz (congrArg Q he)
  · refine (jetSize.pull hs h.smooth hH hb).trans ?_
    refine (mul_le_mul hW (hg'.trans ?_) (jetSize.nonneg _ _ _) (Real.exp_pos _).le).trans_eq he
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self C) (zero_le_one.trans hv))
  have hd := h.error.changeOrd (a := v.2)
  have he' := jetSize.pull (F := S.live - S.frozen (Q v)) hs (h.smooth.sub h.hol.restrictScalars.contDiffAt) hH hb
  refine hm.absorb hd (jetSize.nonneg _ _ _) (he'.trans ?_)
  refine mul_le_mul_of_nonneg_right (le_trans hW ?_) (jetSize.nonneg _ _ _)
  exact (le_mul_of_one_le_right (Real.exp_pos _).le
    (Real.one_le_exp_iff.mpr (mul_nonneg (abs_nonneg _) (zero_le_one.trans hv)))).trans_eq he

theorem FreezingSince.mapOrd (h : L.FreezingSince k M bg J i F)
    (hg : AnalyticOnNhd ℂ g V) (hm : MapsTo g V J) :
    L.FreezingSince k M (fun j => bg j ∘ g) V i (F ∘ Prod.map id g) := by
  obtain ⟨S,hs,hh⟩ := h
  refine ⟨_,hs.mapOrd g,?_⟩
  intro A hA β m _ B U p T ord K ho
  filter_upwards [hh A hA T (ho.compose hg hm),TestPath.small_parameters one_pos] with e hh he N
  obtain ⟨r,hr,C,hC⟩ := hh N
  obtain ⟨H,hH,hb⟩ := jetSize.map_bound (hg.mono ho.subset) ho.band.compact n N
  let W := |C|+|(N+1)*N.factorial*H^N|
  refine ⟨r/2,half_pos hr,W,?_⟩
  have ht := ((ho.band.higher (Fin.zero_le i)).mem.filter_mono (T.active_zone i e 0)).filter_mono (T.later (Nat.zero_le k))
  filter_upwards [hC,ht,T.priced (i := i) ord he k (half_pos hr) W] with x hx ht hv
  exact FrozenAt.mapOrd hx (hg _ (ho.subset ht)) hH (hb _ ht) hv

theorem FreezingSinceTree.mapOrd {D : Tree n Y q} {h : q ≤ n+1} (hf : L.FreezingSinceTree k M bg J D h)
    (hg : AnalyticOnNhd ℂ g V) (hm : MapsTo g V J) :
    L.FreezingSinceTree k M (fun j => bg j ∘ g) V (Tree.mapOrd g D) h := by
  induction D with
  | pair => trivial
  | step F I H ih => exact ⟨hf.1.mapOrd hg hm,fun t => ih t (hf.2 t)⟩

theorem FreezingOnTree.mapOrd {D : Tree n Y q} {h : q ≤ n+1} (hf : L.FreezingOnTree M bg J D h)
    (hg : AnalyticOnNhd ℂ g V) (hm : MapsTo g V J) :
    L.FreezingOnTree M (fun j => bg j ∘ g) V (Tree.mapOrd g D) h := ((hf.since 0).mapOrd hg hm).on

end Hilbert16.Flags.Layout
