module

public import Hilbert16.Flags.Promotion
public import Hilbert16.Flags.RateBounds

@[expose] public section

/-!
# Transversality of the promoted graph

Test on a tangent vector annihilating all extended coordinates
except the auxiliary one. Every smaller node then varies at most
polynomially in the size of the pivot times the variation of the
auxiliary coordinate. In the graph equation its logarithm has
exponentially larger variation. Thus that variation must vanish.
-/

open Filter Asymptotics Function Set
open scoped Topology Classical

noncomputable section

namespace Hilbert16.Flags.Frame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l : Filter E} {f g : Frame E} {x y z t : E → ℝ}

theorem Extends.analytic (he : f.Extends g (-log t)) (ht : t ∈ f.ordinary) {a : E}
    (ha : ∀ y ∈ f.nodes, AnalyticAt ℝ y a) (hdep : ∀ y ∈ g.dependent, 0 < y a) (hn : t a ≠ 0) :
    ∀ y ∈ g.nodes, AnalyticAt ℝ y a := by
  let P : Submodule ℝ (E → ℝ) :=
    { carrier := {y | AnalyticAt ℝ y a}
      zero_mem' := analyticAt_const
      add_mem' := fun h h' => h.add h'
      smul_mem' := fun _ _ h => h.const_smul }
  have ht' := ha t (Finset.mem_union_right _ ht)
  have hlog : AnalyticAt ℝ (log t) a := by
    rcases lt_or_gt_of_ne hn with h | h
    · have hh : log t = Real.log ∘ (-t) := funext fun _ => (Real.log_neg_eq_log _).symm
      rw [hh]
      exact (analyticAt_log (neg_pos.mpr h)).comp (x := a) ht'.neg
    exact (analyticAt_log h).comp ht'
  exact he.forward P ha hlog.neg fun y hy h => (analyticAt_log (hdep y hy)).comp
    (show AnalyticAt ℝ y a from h)

def still (g : Frame E) (t : E → ℝ) (a v : E) :=
  ∀ y ∈ g.coords.erase t, fderiv ℝ y a v = 0

def variation (g : Frame E) (t : E → ℝ) (hx : Tendsto x l atTop) : Submodule ℝ (E → ℝ) where
  carrier := {y | ∃ k : ℕ, ∀ᶠ a in l, DifferentiableAt ℝ y a ∧
    ∀ v, g.still t a v → |fderiv ℝ y a v| ≤ x a^k * |fderiv ℝ t a v|}
  zero_mem' := by
    refine ⟨0,Eventually.of_forall fun a => ⟨differentiableAt_const _,fun v _ => ?_⟩⟩
    simp
  add_mem' := by
    rintro y z ⟨k,hk⟩ ⟨m,hm⟩
    refine ⟨max k m + 1,?_⟩
    filter_upwards [hk,hm,hx.eventually_ge_atTop 2] with a hk hm hx
    refine ⟨hk.1.add hm.1,fun v hv => ?_⟩
    rw [fderiv_add hk.1 hm.1,add_apply]
    refine ((abs_add_le ..).trans (add_le_add (hk.2 v hv) (hm.2 v hv))).trans ?_
    rw [← add_mul,pow_succ']
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    have hx1 : 1 ≤ x a := by linarith
    linarith only [pow_le_pow_right₀ hx1 (le_max_left k m),pow_le_pow_right₀ hx1 (le_max_right k m),
      mul_le_mul_of_nonneg_right hx (show 0 ≤ x a ^ max k m by positivity)]
  smul_mem' := by
    rintro c y ⟨k,hk⟩
    refine ⟨k+1,?_⟩
    filter_upwards [hk,hx.eventually_ge_atTop |c|] with a hk hx
    refine ⟨hk.1.const_smul c,fun v hv => ?_⟩
    rw [fderiv_const_smul hk.1,smul_apply,smul_eq_mul,abs_mul,pow_succ',mul_assoc]
    exact mul_le_mul hx (hk.2 v hv) (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem coords_variation (hx : Tendsto x l atTop) (hy : y ∈ g.coords)
    (hd : ∀ᶠ a in l, DifferentiableAt ℝ y a) : y ∈ g.variation t hx := by
  refine ⟨0,hd.mono fun a ha => ⟨ha,fun v hv => ?_⟩⟩
  rw [pow_zero,one_mul]
  by_cases h : y = t
  · rw [h]
  rw [hv y (Finset.mem_erase.mpr ⟨h,hy⟩),abs_zero]
  exact abs_nonneg _

theorem Valid.variation [l.NeBot] (hg : g.Valid l) (hx : Tendsto x l atTop)
    (hd : ∀ᶠ a in l, ∀ y ∈ g.nodes, DifferentiableAt ℝ y a) :
    ∀ y ∈ g.scales, y =O[l] x → y ∈ g.variation t hx := by
  let P := g.variation t hx
  have h1 : (1 : E → ℝ) ∈ P :=
    ⟨0,Eventually.of_forall fun _ => ⟨differentiableAt_const _,fun _ _ => by simp⟩⟩
  have ho : ∀ z ∈ g.ordinary, z ∈ P := fun z hz =>
    coords_variation hx (Finset.mem_union_right _ hz) (hd.mono fun _ h => h _ (Finset.mem_union_right _ hz))
  refine hg.scales.induct fun y hy ih hb => ?_
  have hdy := hd.mono fun _ h => h y (Finset.mem_union_left _ hy)
  by_cases hdep : y ∈ g.dependent
  · have hl : log y ∈ P := by
      refine Submodule.span_le.mpr ?_ (hg.triangular y hdep)
      rintro z ((⟨hz,hs⟩ | hz) | rfl)
      · exact ih _ hz hs (hs.isBigO.trans hb)
      · exact ho z hz
      exact h1
    obtain ⟨k,hk⟩ := hl
    refine ⟨2+k,?_⟩
    have hs := (hb.trans_isLittleO (littleO_square hx)).bound one_pos
    filter_upwards [hdy,hk,hs,(hg.scales.grows _ hy).eventually_gt_atTop 0] with a hd hk hs hp
    refine ⟨hd,fun v hv => ?_⟩
    have he := hk.2 v hv
    have hh : fderiv ℝ (log y) a = (y a)⁻¹ • fderiv ℝ y a := (hd.hasFDerivAt.log hp.ne').fderiv
    rw [hh,smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hp,inv_mul_eq_div,div_le_iff₀ hp] at he
    rw [one_mul,Real.norm_of_nonneg hp.le,Real.norm_of_nonneg (sq_nonneg _)] at hs
    rw [pow_add,mul_assoc]
    have hpos : 0 ≤ x a^k * |fderiv ℝ t a v| := (abs_nonneg _).trans (hk.2 v hv)
    exact he.trans ((mul_le_mul_of_nonneg_left hs hpos).trans_eq (mul_comm ..))
  exact coords_variation hx (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy,hdep⟩)) hdy

theorem EscapeEquation.variation [l.NeBot] (e : g.EscapeEquation l x) (hg : g.Valid l)
    (hx : Tendsto x l atTop) (hd : ∀ᶠ a in l, ∀ y ∈ g.nodes, DifferentiableAt ℝ y a) :
    x ∈ g.variation t hx := by
  let P := g.variation t hx
  have hp := (controls_of_remainder e.positive (hg.scales.grows _ e.pivot.property) e.remainder).2
  have he : ∀ y ∈ g.scales, e.coeff y • y ∈ P := by
    intro y hy
    by_cases hc : e.coeff y = 0
    · rw [hc,zero_smul]; exact P.zero_mem
    refine P.smul_mem _ (hg.variation hx hd _ hy ?_)
    by_cases h : y = e.pivot.val
    · rwa [h]
    exact (e.leading _ hy hc h).isBigO.trans hp
  have hb : e.background ∈ P := by
    refine Submodule.span_le.mpr ?_ e.affine
    exact fun y hy => coords_variation hx (Finset.mem_union_right _ hy)
      (hd.mono fun _ h => h _ (Finset.mem_union_right _ hy))
  change x ∈ P
  rw [e.identity]
  exact P.add_mem (P.sum_mem he) hb

theorem EscapeEquation.transverse [l.NeBot] (e : g.EscapeEquation l (-log t)) (hg : g.Valid l)
    (ht : t ∈ g.ordinary) (hx : Tendsto t l (𝓝 0)) (hn : ∀ᶠ a in l, t a ≠ 0)
    (hd : ∀ᶠ a in l, ∀ y ∈ g.nodes, DifferentiableAt ℝ y a) :
    ∀ᶠ a in l, ∀ v, g.still t a v → fderiv ℝ t a v = 0 := by
  have hX := negative_log_grows hx hn
  obtain ⟨k,hk⟩ := e.variation (t := t) hg hX hd
  have hm := eventually_lt ((Real.isLittleO_pow_exp_atTop (n := k)).comp_tendsto hX)
    (Real.tendsto_exp_atTop.comp hX)
  filter_upwards [hd,hn,hk,hm] with a hd hn hk hm v hv
  change (-log t) a ^ k < Real.exp (-Real.log (t a)) at hm
  rw [Real.exp_neg,Real.exp_log_eq_abs hn] at hm
  have hdt := hd t (Finset.mem_union_right _ ht)
  have he : fderiv ℝ (-log t) a = -((t a)⁻¹ • fderiv ℝ t a) := (hdt.hasFDerivAt.log hn).neg.fderiv
  have hh := hk.2 v hv
  rw [he,neg_apply,smul_apply,smul_eq_mul,abs_neg,abs_mul,abs_inv] at hh
  by_contra hne
  exact (mul_lt_mul_of_pos_right hm (abs_pos.mpr hne)).not_ge hh

variable {ι : Type*} [Fintype ι] {l : Filter (ι → ℝ)} [l.NeBot]
  {f g : Frame (ι → ℝ)} {t : (ι → ℝ) → ℝ}

/-- Independent coordinates of the promoted chart. -/
def promoted (g : Frame (ι → ℝ)) (t : (ι → ℝ) → ℝ) (a : ι → ℝ) : ↥(g.coords.erase t) → ℝ :=
  fun i => i.val a

/-- Lemma 4.6, regularity. The old ordinary coordinates may occur
in the affine backgrounds of the triangular system. -/
theorem Extends.rank (he : f.Extends g (-log t)) (hg : g.Valid l) (ht : t ∈ f.ordinary)
    (hx : Tendsto t l (𝓝 0)) (hn : ∀ᶠ a in l, t a ≠ 0)
    (hc : f.coords.card ≤ Fintype.card ι)
    (ha : ∀ᶠ a in l, (∀ y ∈ f.nodes, AnalyticAt ℝ y a) ∧ Injective (fderiv ℝ f.chart a)) :
    (g.coords.erase t).card = Fintype.card ι ∧
      ∀ᶠ a in l, (∀ y ∈ g.nodes, AnalyticAt ℝ y a) ∧
        AnalyticAt ℝ (g.promoted t) a ∧ Bijective (fderiv ℝ (g.promoted t) a) := by
  have hy : t ∈ g.ordinary := he.ordinary ht
  have hg' : ∀ᶠ a in l, ∀ y ∈ g.nodes, AnalyticAt ℝ y a := by
    filter_upwards [ha,hg.domain_mem,hn] with a ha hg hn
    exact he.analytic ht ha.1 hg hn
  obtain ⟨e⟩ := hg.escape (negative_log_grows hx hn) he.equation
  have hd := e.transverse hg hy hx hn (hg'.mono fun _ h y hy => (h y hy).differentiableAt)
  have hj : ∀ᶠ a in l, AnalyticAt ℝ (g.promoted t) a ∧ Injective (fderiv ℝ (g.promoted t) a) := by
    filter_upwards [ha,hg',hd] with a hf hg hd
    have hp : AnalyticAt ℝ (g.promoted t) a :=
      AnalyticAt.pi fun i => hg i.val (g.coords_subset_nodes (Finset.mem_of_mem_erase i.property))
    have hh : AnalyticAt ℝ f.chart a :=
      AnalyticAt.pi fun i => hf.1 i.val (f.coords_subset_nodes i.property)
    refine ⟨hp,?_⟩
    have hv : ∀ v, fderiv ℝ (g.promoted t) a v = 0 → v = 0 := by
      intro v hv
      have hw : g.still t a v := by
        intro y hy
        have h := fderiv_apply hp.differentiableAt (⟨y,hy⟩ : ↥(g.coords.erase t))
        change fderiv ℝ y a = _ at h
        rw [h,ContinuousLinearMap.comp_apply,hv,map_zero]
      have hz : fderiv ℝ f.chart a v = 0 := by
        ext i
        have h := DFunLike.congr_fun (fderiv_apply hh.differentiableAt i) v
        change fderiv ℝ i.val a v = fderiv ℝ f.chart a v i at h
        rw [← h]
        by_cases hi : i.val = t
        · rw [hi]; exact hd v hw
        exact hw _ (Finset.mem_erase.mpr ⟨hi,he.coords i.property⟩)
      exact hf.2 (hz.trans (map_zero _).symm)
    exact fun v w h => sub_eq_zero.mp (hv _ (by rw [map_sub,h,sub_self]))
  have hdim : Module.finrank ℝ (ι → ℝ) = Module.finrank ℝ (↥(g.coords.erase t) → ℝ) := by
    obtain ⟨a,_,hj⟩ := hj.exists
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective
      (f := (fderiv ℝ (g.promoted t) a).toLinearMap) hj) ?_
    have ht' : t ∈ g.coords := Finset.mem_union_right _ hy
    have hd := Finset.card_erase_add_one ht'
    have hh := he.count
    have hs : (g.coords.erase t).card ≤ Fintype.card ι := by omega
    simpa using hs
  refine ⟨by simpa using hdim.symm,?_⟩
  filter_upwards [hg',hj] with a hg hj
  exact ⟨hg,hj.1,hj.2,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (fderiv ℝ (g.promoted t) a).toLinearMap)).mp hj.2⟩

/-- Promotion for a sequence in the domain of an initial flag chart. -/
theorem promote_chart (a : ℕ → ι → ℝ) (hf : f.Initial) (hr : Reaches (map a atTop) f g)
    (hs : g.Saturated (map a atTop)) (hd : g.Decided (map a atTop)) (ht : t ∈ g.ordinary)
    (hx : Tendsto t (map a atTop) (𝓝 0)) (hn : ∀ᶠ x in map a atTop, t x ≠ 0) :
    ∃ (σ : ℕ → ℕ) (k : Frame (ι → ℝ)), StrictMono σ ∧ g.Extends k (-log t) ∧
      (k.coords.erase t).card = Fintype.card ι ∧
      let l := map (a ∘ σ) atTop
      k.Valid l ∧ k.Saturated l ∧ k.Decided l ∧ Nonempty (k.EscapeEquation l (-log t)) ∧
        ∀ᶠ x in l, AnalyticAt ℝ (k.promoted t) x ∧ Bijective (fderiv ℝ (k.promoted t) x) := by
  obtain ⟨σ,k,hm,he,hv,hs,hd,eqn⟩ := promote_sequence a hr.valid hs hd hx hn
  have hk : map (a ∘ σ) atTop ≤ map a atTop := by rw [← map_map]; exact map_mono hm.tendsto_atTop
  obtain ⟨hc,hi⟩ := hr.regular hf
  obtain ⟨hcard,hreg⟩ := he.rank hv ht (hx.mono_left hk) (hn.filter_mono hk) hc.le
    (Eventually.mono (hk hr.valid.domain_mem) fun x hx => ⟨hr.nodes_analytic hf hx,(hi x hx).1⟩)
  exact ⟨σ,k,hm,he,hcard,hv,hs,hd,eqn,hreg.mono fun _ h => h.2⟩

end Hilbert16.Flags.Frame
