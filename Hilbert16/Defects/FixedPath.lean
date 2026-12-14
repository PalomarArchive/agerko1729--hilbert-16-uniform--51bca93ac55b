module

public import Hilbert16.Defects.Forward
public import Hilbert16.Flags.FixedPath

@[expose] public section

/-! Fixed-path version of the defect estimates. The starting point on
the ray may change when the positive defect rate is specified. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Set Topology Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {i j : Fin (n+1)}
  {M K A B C U ε J T T' X W c ρ R q Y : ℝ} {N : ℕ} {z : ℂ}

namespace Along

variable (D : L.Along a b M A B C U ε N i T)
include D

lemma grows (j : Fin (n+1)) : Tendsto (L.realPath a b j) atTop atTop :=
  PointRate.grows (D.track.value j)

lemma gap_grows : Tendsto (L.gapAt a b i) atTop atTop :=
  PointRate.grows (D.track.gap _ _ (prev_lt D.track.nz))

/-- Increasing the threshold while retaining the entire tail of the path. -/
lemma shift (T' : ℝ) : ∃ B' ≤ B, L.Along a b M A B' C U ε N i T' := by
  obtain ⟨d,hd⟩ := eventually_atTop.mp (((D.grows (prev i)).eventually_ge_atTop T').and
    ((D.gap_grows.eventually_ge_atTop T').and (eventually_ge_atTop (-B))))
  have he (v) (hv : - -d ≤ v) : -B ≤ v := (hd v (by linarith)).2.2
  refine ⟨-d,by linarith [(hd d le_rfl).2.2],?_,fun u hu => D.floor u (he _ hu),?_,
    fun r hr u hu => D.dep r hr u (he _ hu),fun j z hz => D.strip j z ⟨he _ hz.1,hz.2⟩⟩
  · exact ⟨convex_Ici _,D.track.nz,D.track.fixed,fun j u hu => D.track.value j u (he _ hu),
      fun j k hk u hu => D.track.gap j k hk u (he _ hu),fun u hu => D.track.adjacent u (he _ hu)⟩
  intro u hu
  obtain ⟨h₁,h₂,_⟩ := hd u (by linarith)
  exact ⟨h₁,h₂⟩

/-- Along every such fixed path, all four comparisons hold on a tail. -/
theorem fixed_comparisons (P : Request M C U ε J K N) (hc : 0 < c) (hρ : 0 < ρ)
    (hR : 0 ≤ R) (hq : 0 < q) (hY : 0 ≤ Y) :
    ∃ B' ≤ B, ∃ T', ε ≤ 2*c*T' ∧ L.Along a b M A B' C U ε N i T' ∧
      L.Comparisons a b M K A B' C U ε J c ρ R q Y i := by
  obtain ⟨T',he,hT'⟩ := P.comparisons (L := L) (A := A) (by linarith [D.track.fixed]) hc hρ hR hq hY
  obtain ⟨B',hB,D'⟩ := D.shift T'
  exact ⟨B',hB,T',he,D',hT' D'⟩

lemma target_grows : Tendsto (L.targetWeight a b i) atTop atTop := by
  have ht := (Real.tendsto_exp_atTop.comp (D.gap_grows.atTop_div_const two_pos)).atTop_div_const
    (by norm_num : (0:ℝ)<16)
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [eventually_ge_atTop (-B)] with v hv
  have h := D.track.g.exp_weight hv
  rw [Rate.weight,D.track.speed hv] at h
  exact (div_le_iff₀ (by norm_num)).mpr (h.trans_eq (mul_comm _ _))

lemma junction_grows (j : Fin (n+1)) : Tendsto (L.junctionWeight a b j) atTop atTop := by
  have ht := (Real.tendsto_exp_atTop.comp ((D.grows j).atTop_div_const two_pos)).atTop_div_const
    (by norm_num : (0:ℝ)<16)
  refine tendsto_atTop_mono' _ ?_ ht
  filter_upwards [eventually_ge_atTop (-B)] with v hv
  exact (div_le_iff₀ (by norm_num)).mpr (((D.track.log j).exp_weight hv).trans_eq (mul_comm _ _))

end Along

lemma CostBounds.exponential (h : L.CostBounds a b M K B c ρ R q Y i z X W) :
    Real.exp (z.re/2) ≤ W :=
  (Real.exp_le_exp.mpr (by linarith [Real.add_one_le_exp z.re])).trans h.envelope

end Hilbert16.Flags.Layout

