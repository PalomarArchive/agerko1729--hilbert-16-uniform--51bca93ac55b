module

public import Hilbert16.Interior.Estimates
public import Hilbert16.Assembly.Intersection

@[expose] public section

/-!
# Complete margins in the independent arguments (§13.2)

A common cap suffices for the profile amplitudes, initial
state and the two small gains. The coefficient of the
vanishing difference admits a fixed cap of two. Neither
clock needs an upper bound. The endpoint is analytic even
at bounded corners of this domain.
-/

namespace Hilbert16.Interior

open Dulac Filter Set Function
open scoped Topology

noncomputable section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ}

def window (D : Domain P) (f : P → ℝ) (hf : ∀ p, AnalyticAt ℝ f p) (r : ℝ) : Domain P :=
  D.restrict (fun x => r^2-(f x)^2) (fun x _ => analyticAt_const.sub ((hf x).fun_pow 2))

theorem mem_window (D : Domain P) (f : P → ℝ) (hf : ∀ p, AnalyticAt ℝ f p)
    {r : ℝ} (hr : 0 ≤ r) (x : P) :
    x ∈ (window D f hf r).U ↔ x ∈ D.U ∧ |f x| < r := by
  change (x ∈ D.U ∧ 0 < r^2-(f x)^2) ↔ _
  rw [sub_pos,← sq_abs (f x),sq_lt_sq₀ (abs_nonneg _) hr]

def ampBox (δ : ℝ) : Domain (Amplitudes n) :=
  Domain.all fun i : Fin n => window Domain.whole (fun a => a i)
    (fun _ => analyticAt_pi_iff.mp analyticAt_id i) δ

theorem mem_ampBox {δ : ℝ} (hδ : 0 < δ) (a : Amplitudes n) :
    a ∈ (ampBox δ).U ↔ ‖a‖ < δ := by
  rw [ampBox,Domain.mem_all,pi_norm_lt_iff hδ]
  simp only [mem_window _ _ _ hδ.le,Domain.whole,mem_univ,true_and,Real.norm_eq_abs]

def both (D E : Domain P) := Domain.all (fun b : Bool => if b then D else E)

theorem mem_both (D E : Domain P) (p : P) : p ∈ (both D E).U ↔ p ∈ D.U ∧ p ∈ E.U := by
  rw [both,Domain.mem_all]
  exact ⟨fun h => ⟨h true,h false⟩,fun h b => by cases b; exact h.2; exact h.1⟩

namespace Model

abbrev Point (P : Type) (n : ℕ) := Args P n × ℝ

def slots (i : Fin 5) (p : Point P n) := p.1.2.2 i

theorem analytic_slots (i : Fin 5) (x : Point P n) : AnalyticAt ℝ (slots i) x :=
  analyticAt_pi_iff.mp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)) i

def domain (D : Domain P) (δ : ℝ) : Domain (Point P n) :=
  let F : Domain (Point P n) := both
    (D.pull (fun p => p.1.1) (fun _ => analyticAt_fst.comp analyticAt_fst))
    ((ampBox δ).pull (fun p => p.1.2.1)
      (fun _ => analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)))
  let F := F.restrict (slots 0) (fun x _ => analytic_slots _ x)
  let F := F.restrict (slots 4) (fun x _ => analytic_slots _ x)
  let F := window F (slots 3) (analytic_slots 3) 2
  let F := window F (slots 1) (analytic_slots 1) δ
  let F := window F (slots 2) (analytic_slots 2) δ
  window F Prod.snd (fun _ => analyticAt_snd) δ

theorem mem_domain (D : Domain P) {δ : ℝ} (hδ : 0 < δ) (p : Point P n) :
    p ∈ (domain D δ).U ↔ p.1.1 ∈ D.U ∧ ‖p.1.2.1‖ < δ ∧
      0 < slots 0 p ∧ 0 < slots 4 p ∧ |slots 3 p| < 2 ∧
      |slots 1 p| < δ ∧ |slots 2 p| < δ ∧ |p.2| < δ := by
  unfold domain
  simp only [mem_window _ _ _ hδ.le,mem_window _ _ _ (show (0:ℝ) ≤ 2 by norm_num),
    Domain.restrict,mem_inter_iff,mem_preimage,mem_Ioi,mem_both,Domain.pull,mem_ampBox hδ,and_assoc]

def corner (K : Set P) (δ : ℝ) : Set (Point P n) :=
  {p | p.1.1 ∈ K ∧ ‖p.1.2.1‖ ≤ δ ∧ 0 ≤ slots 0 p ∧ 0 ≤ slots 4 p ∧ |slots 3 p| ≤ 2 ∧
    |slots 1 p| ≤ δ ∧ |slots 2 p| ≤ δ ∧ |p.2| ≤ δ}

theorem domain_sub {K : Set P} (D : Domain P) (h : D.U ⊆ K) {δ : ℝ} (hδ : 0 < δ) :
    (domain (n := n) D δ).U ⊆ corner K δ := by
  intro x hx
  obtain ⟨hK,ha,hL,hW,hc,hb,hB,hu⟩ := (mem_domain D hδ x).mp hx
  exact ⟨h hK,ha.le,hL.le,hW.le,hc.le,hb.le,hB.le,hu.le⟩

variable (M : Model P n)

def weight := 1 + 1/M.lam + 2*∑ i, 1/M.profiles.r i

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem weight_pos : 0 < M.weight := by
  have h : 0 ≤ ∑ i, 1/M.profiles.r i :=
    Finset.sum_nonneg fun i _ => (one_div_pos.mpr (M.profiles.positive i)).le
  unfold weight
  linarith [one_div_pos.mpr M.pos]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
theorem mass_le {K : Set P} {δ : ℝ} {p : Point P n} (hp : p ∈ corner K δ) :
    M.mass p.1 ≤ δ*M.weight := by
  obtain ⟨_,ha,hL,_,hc,hb,hB,_⟩ := hp
  have hδ : 0 ≤ δ := (norm_nonneg _).trans ha
  have h₁ : 0 ≤ M.profiles.mass p.1.2.1 :=
    Finset.sum_nonneg fun i _ => div_nonneg (abs_nonneg _) (M.profiles.positive i).le
  have h₂ : M.profiles.mass p.1.2.1 ≤ δ*∑ i, 1/M.profiles.r i := by
    rw [Profile.mass,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm _ i).trans ha)
      (one_div_pos.mpr (M.profiles.positive i)).le
  have h₃ := mul_le_mul hB (min_le_right (slots 0 p) (1/M.lam))
    (le_min hL (one_div_pos.mpr M.pos).le) hδ
  have h₄ := mul_le_mul hc h₂ h₁ (show (0:ℝ) ≤ 2 by norm_num)
  exact (add_le_add (add_le_add hb h₃) h₄).trans_eq (by unfold weight; ring)

theorem box [CompleteSpace P] {K : Set P} {ρ r : ℝ} (hc : IsCompact K)
    (hρ : 0 < ρ) (hr : 0 < r) (h : M.Regular K ρ r) :
    ∃ δ > 0, δ ≤ ρ ∧ ∀ p ∈ corner K δ,
      p ∈ valid M.field ∧ (∀ t ∈ Time, |solution M.field p t| < r) ∧
        AnalyticAt ℝ (endpoint M.field) p := by
  obtain ⟨C,hC,hs⟩ := M.solve hc hr h
  have hd : 0 < 1 + C*M.weight := add_pos zero_lt_one (mul_pos hC M.weight_pos)
  let δ := min ρ ((r/2)/(1+C*M.weight))
  have he : δ*(1+C*M.weight) ≤ r/2 := (le_div_iff₀ hd).mp (min_le_right _ _)
  refine ⟨δ,lt_min hρ (div_pos (half_pos hr) hd),min_le_left _ _,fun p hp => ?_⟩
  have hm := M.mass_le hp
  obtain ⟨hK,ha,hL,hW,_,_,_,hu⟩ := hp
  apply hs p.1 p.2 ⟨hK,ha.trans (min_le_left _ _),hL,hW⟩
  linarith [mul_le_mul_of_nonneg_left hm hC.le]

end Model
end
end Hilbert16.Interior
