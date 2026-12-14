module

public import Hilbert16.Flags.SideRates

@[expose] public section

/-! One-rate Gevrey transfer through a finite cutoff near the
side of the current band. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n q : ℕ} {L : Layout f l n}

lemma sideTail_index {I : Type} (Q : Index I) (D : I → Tree n Y q) (F : Point n Y → ℂ) (i : Fin (n+1)) (d : ℝ) :
    sideTail i (Q.node D F) d = F - ∑ u ∈ Q.cut d, Expansion.weight (coord i) (-(Q.rate u)) * (D u).root := by
  change F - ∑ t ∈ Q.support.cut d, Expansion.weight (coord i) (-t) * (Q.next D t).root = _
  rw [Q.support_cut,Finset.sum_image Q.injective.injOn]
  simp only [Index.next_rate]

lemma index_cut_initial (Q : Index ℕ) (hq : StrictMono Q.rate) {d : ℝ} (hd : Q.rate 0 ≤ d) :
    ∃ v, Q.cut d = Finset.range (v+1) ∧ d < Q.rate (v+1) := by
  have hn : (Q.cut d).Nonempty := ⟨0,(Q.mem_cut _ _).mpr hd⟩
  let v := (Q.cut d).max' hn
  have hv := (Q.mem_cut _ _).mp (Finset.max'_mem _ hn)
  refine ⟨v,?_,lt_of_not_ge fun he => (Nat.lt_succ_self v).not_ge (Finset.le_max' _ _ ((Q.mem_cut _ _).mpr he))⟩
  ext t
  rw [Finset.mem_range,Nat.lt_succ_iff]
  exact ⟨Finset.le_max' _ _,fun h => (Q.mem_cut _ _).mpr ((hq.monotone h).trans hv)⟩

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} (P : L.Model bg J)

def Model.restrict {K : Set Y} (hk : K ⊆ J) : L.Model bg K :=
  ⟨P.r,P.c,P.γ,P.ρ,P.pos,P.rate,P.dep,P.support,P.a,P.endpt,P.g,P.E,
    fun j _ h => P.background j _ (hk h),fun _ h => P.affine _ (hk h),
    fun v u hu m _ h => P.analytic v u hu m _ (hk h),
    fun v u hu m _ h => P.bound v u hu m _ (hk h),fun u Q h ⟨S,hs,hc,he⟩ =>
      P.endpoint u Q h ⟨S,hs.trans hk,hc,he⟩⟩

lemma Model.side_value {i : Fin (n+1)} (hi : P.r ≤ i) :
    Expansion.Subexponential (L.sideFilter bg J i) (height i) P.value := by
  intro a ha
  refine ⟨0,?_⟩
  refine ⟨0,?_⟩
  filter_upwards [P.safe] with A h β m _ B U p T ord K hu
  obtain ⟨_,_,C,_,hC⟩ := P.passage hu h
  have ht := Real.tendsto_exp_atTop.comp (((T.re_large i 0).mono_left (T.flank_le i 0)).const_mul_atTop ha)
  filter_upwards [ht.eventually_ge_atTop C,hC.filter_mono ((T.flank_le i 0).trans (T.zone_le hi 0))] with x hx hy
  change ‖T.eval ord P.value x‖ ≤ Real.exp (0 - -a * T.re i x)
  rw [neg_mul,zero_sub,neg_neg]
  exact hy.2.trans hx

lemma SideFit.single_zero {i : Fin (n+1)} {F : Point n Y → ℂ} (D : Tree n Y q)
    (he : D.root = F) (hg : Expansion.Subexponential (L.sideFilter bg J i) (height i) F) :
    L.SideFit bg J ((Index.single 0).node (fun _ => D) F) i := by
  refine make fun d => ?_
  rw [sideTail_index]
  by_cases h : 0 ≤ d
  · have ht : (Index.single 0).cut d = {()} := by ext t; cases t; simp [Index.mem_cut,Index.single,h]
    rw [ht,Finset.sum_singleton,he]
    refine ⟨0,Eventually.of_forall fun w => ?_⟩
    simp [Expansion.weight,Index.single,(Real.exp_pos _).le]
  have ht : (Index.single 0).cut d = ∅ := by ext t; simp [Index.mem_cut,Index.single,h]
  rw [ht,Finset.sum_empty,sub_zero]
  simpa only [neg_neg] using hg (-d) (neg_pos.mpr (lt_of_not_ge h))

theorem Model.side_actions [l.NeBot] (hc : IsCompact J) (D : ℕ → Tree n Y q)
    (hd : ∀ v, (D v).root = P.row (prev P.r) v) :
    L.SideFit bg J ((Index.actions P.pos P.rate).node D P.value) P.r := by
  let Q := Index.actions P.pos P.rate
  have h₀ : Q.rate 0 = 0 := by simp [Q,Index.actions,Moving.frequency]
  have hm : StrictMono Q.rate := Moving.frequency_strict P.pos P.rate
  refine SideFit.make fun d => ?_
  rw [sideTail_index Q]
  by_cases h : 0 ≤ d
  swap
  · have ht : Q.cut d = ∅ := by
      ext t
      simp only [Q.mem_cut,Finset.notMem_empty,iff_false]
      exact fun ht => h (h₀ ▸ (hm.monotone (Nat.zero_le _)).trans ht)
    rw [ht,Finset.sum_empty,sub_zero]
    simpa only [neg_neg] using P.side_value le_rfl (-d) (neg_pos.mpr (lt_of_not_ge h))
  obtain ⟨v,hv,hv'⟩ := index_cut_initial Q hm (h₀.trans_le h)
  rw [hv]
  simp only [hd]
  let k := L.sideFilter bg J P.r
  obtain ⟨_,ha⟩ := P.endpoint Prod.snd P.action P.side_rates.domain ⟨J,Subset.rfl,hc,L.side_mem _ _ _⟩
  have hg : One.Bounded k P.E (P.columns Prod.snd) := fun v u hu =>
    (L.side_mem bg J P.r).mono fun w hw j => P.bound v u hu j _ hw
  have he : d < ((v:ℝ)+1)*P.γ*P.ρ := by simpa [Q,Index.actions,Moving.frequency] using hv'
  have hs := P.side_rates.extract P.pos hg ha he
  have hz := ((Fin.zero_le _).trans_lt (L.child_lt P.dep)).ne'
  have hu : ∀ w, P.action w = (P.ρ:ℂ)*coord P.r w + P.charge (Finset.Iic (prev P.r)) w := by
    intro w
    unfold Model.action
    rw [Moving.iio_prev hz]
    rfl
  rw [One.rows_split hu] at hs
  exact hs

end Hilbert16.Flags.Layout



