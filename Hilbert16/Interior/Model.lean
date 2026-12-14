module

public import Hilbert16.Interior.Layer

@[expose] public section

/-!
# Real domain estimates for the layer rules (§13.2)

The coefficients multiplying an ordinary bounded term, a single
endpoint layer, a difference vanishing at zero profiles, and
damping vary independently. The large clock is also independent.
Setting unused coefficients to zero specializes the field to
the box rules B–E. In A and F one can include the bounded
state factors of the profiles inside the analytic coefficient.
-/

namespace Hilbert16.Interior

open Dulac Filter Set Function
open scoped Topology

noncomputable section

abbrev Amplitudes (n : ℕ) := Fin n → ℝ
abbrev Tensor (P : Type) (n : ℕ) := P × Amplitudes n × ℝ × ℝ
abbrev Args (P : Type) (n : ℕ) := P × Amplitudes n × (Fin 5 → ℝ)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}

def working (K : Set P) (ρ r : ℝ) : Set (Tensor P n) :=
  K ×ˢ Metric.closedBall 0 ρ ×ˢ Time ×ˢ Icc (-r) r

omit [NormedSpace ℝ P] in
theorem compact_working {K : Set P} (h : IsCompact K) (ρ r : ℝ) :
    IsCompact (working (n := n) K ρ r) :=
  h.prod ((isCompact_closedBall ..).prod (isCompact_Icc.prod isCompact_Icc))

structure Model (P : Type) (n : ℕ) where
  profiles : Profile n
  endAt : Bool
  lam : ℝ
  pos : 0 < lam
  base : Tensor P n → ℝ
  gain : Tensor P n → ℝ
  diff : Tensor P n → ℝ
  damp : Tensor P n → ℝ

namespace Model

variable (M : Model P n)

def tensor (a : Args P n) (u : Plane) : Tensor P n :=
  (a.1,M.profiles.val a.2.1 (a.2.2 0) u.1,layer M.endAt M.lam (a.2.2 0) u.1,u.2)

def reset (q : Tensor P n) : Tensor P n := (q.1,0,q.2.2)

/-- Independent scalar slots in order are L, b, B, c and W. -/
def field (q : Args P n × Plane) : ℝ :=
  let k := q.1.2.2
  let v := M.tensor q.1 q.2
  (-(k 4*M.damp v))*q.2.2 + k 1*M.base v + k 0*k 2*v.2.2.1*M.gain v +
    k 0*k 3*(M.diff v-M.diff (reset v))

def Regular (K : Set P) (ρ r : ℝ) : Prop :=
  AnalyticOnNhd ℝ M.base (working K ρ r) ∧ AnalyticOnNhd ℝ M.gain (working K ρ r) ∧
  AnalyticOnNhd ℝ M.diff (working K ρ r) ∧ AnalyticOnNhd ℝ M.damp (working K ρ r) ∧
  ∀ v ∈ working K ρ r, 0 ≤ M.damp v

def Input (K : Set P) (ρ : ℝ) (a : Args P n) : Prop :=
  a.1 ∈ K ∧ ‖a.2.1‖ ≤ ρ ∧ 0 ≤ a.2.2 0 ∧ 0 ≤ a.2.2 4

variable {K : Set P} {ρ r : ℝ} {a : Args P n}

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem tensor_mem (hi : Input K ρ a) {u : Plane} (hu : u ∈ Strip r) :
    M.tensor a u ∈ working K ρ r := by
  refine ⟨hi.1,mem_closedBall_zero_iff.mpr ((M.profiles.norm_val_le _ hi.2.2.1 hu.1).trans hi.2.1),
    ⟨(layer_positive ..).le,layer_le_one _ M.pos.le hi.2.2.1 hu.1⟩,hu.2⟩

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem reset_mem {q : Tensor P n} (hq : q ∈ working K ρ r) : reset q ∈ working K ρ r := by
  have h := (norm_nonneg _).trans (mem_closedBall_zero_iff.mp hq.2.1)
  exact ⟨hq.1,Metric.mem_closedBall_self h,hq.2.2⟩

theorem analytic_field (h : M.Regular K ρ r) (hi : Input K ρ a) {u : Plane} (hu : u ∈ Strip r) :
    AnalyticAt ℝ M.field (a,u) := by
  let q := (a,u)
  have hq : AnalyticAt ℝ (fun x : Args P n × Plane => x.1.2) q := analyticAt_snd.comp analyticAt_fst
  have hk (i : Fin 5) : AnalyticAt ℝ (fun x : Args P n × Plane => x.1.2.2 i) q :=
    analyticAt_pi_iff.mp (analyticAt_snd.comp hq) i
  have ht : AnalyticAt ℝ (fun x : Args P n × Plane => x.2.1) q := analyticAt_fst.comp analyticAt_snd
  have hz : AnalyticAt ℝ (fun x : Args P n × Plane => x.2.2) q := analyticAt_snd.comp analyticAt_snd
  have hl := analytic_layer M.endAt M.lam (hk 0) ht
  have hP : AnalyticAt ℝ (fun x : Args P n × Plane => x.1.1) q := analyticAt_fst.comp analyticAt_fst
  have hv : AnalyticAt ℝ (fun x : Args P n × Plane => M.tensor x.1 x.2) q :=
    hP.prod ((M.profiles.analytic_val (analyticAt_fst.comp hq) (hk 0) ht).prod (hl.prod hz))
  have hzero : AnalyticAt ℝ (fun x : Args P n × Plane => reset (M.tensor x.1 x.2)) q :=
    hP.prod (analyticAt_const.prod (hl.prod hz))
  have hm := M.tensor_mem hi hu
  have h₁ := (h.1 _ hm).comp_of_eq hv rfl
  have h₂ := (h.2.1 _ hm).comp_of_eq hv rfl
  have h₃ := (h.2.2.1 _ hm).comp_of_eq hv rfl
  have h₄ := (h.2.2.2.1 _ hm).comp_of_eq hv rfl
  have h₅ := (h.2.2.1 _ (reset_mem hm)).comp_of_eq hzero rfl
  exact (((((hk 4).mul h₄).neg.mul hz).add ((hk 1).mul h₁)).add
    ((((hk 0).mul (hk 2)).mul hl).mul h₂)).add (((hk 0).mul (hk 3)).mul (h₃.sub h₅))

def Bounded (K : Set P) (ρ r C : ℝ) : Prop :=
  ∀ q ∈ working K ρ r, |M.base q| ≤ C ∧ |M.gain q| ≤ C ∧
    |M.diff q-M.diff (reset q)| ≤ C * ‖q.2.1‖

theorem bound (hc : IsCompact K) (h : M.Regular K ρ r) : ∃ C > 0, M.Bounded K ρ r C := by
  have hw := compact_working (n := n) hc ρ r
  obtain ⟨A,hA⟩ := hw.exists_bound_of_continuousOn h.1.continuousOn
  obtain ⟨B,hB⟩ := hw.exists_bound_of_continuousOn h.2.1.continuousOn
  have hl : LocallyLipschitzOn (working K ρ r) M.diff := by
    intro x hx
    obtain ⟨L,U,hU,hL⟩ := ((h.2.2.1 x hx).contDiffAt (n := 1)).exists_lipschitzOnWith
    exact ⟨L,U,nhdsWithin_le_nhds hU,hL⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hw
  let C := |A| + |B| + L + 1
  have ha : A ≤ C := by dsimp [C]; linarith [le_abs_self A,abs_nonneg B,L.coe_nonneg]
  have hb : B ≤ C := by dsimp [C]; linarith [le_abs_self B,abs_nonneg A,L.coe_nonneg]
  have hd : (L:ℝ) ≤ C := by dsimp [C]; linarith [abs_nonneg A,abs_nonneg B]
  refine ⟨C,by unfold C; positivity,fun q hq => ⟨(hA _ hq).trans ha,(hB _ hq).trans hb,?_⟩⟩
  have he : dist q (reset q) = ‖q.2.1‖ := by simp [reset,Prod.dist_eq]
  have h' := hL.dist_le_mul _ hq _ (reset_mem hq)
  rw [Real.dist_eq,he] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

end Model
end
end Hilbert16.Interior
