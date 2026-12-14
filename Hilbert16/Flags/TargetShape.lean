module

public import Hilbert16.Flags.JointPath
public import Hilbert16.Flags.ActiveBand

@[expose] public section

/-! Membership in the buffered regions can be checked at a
single target and the corresponding real first jet. -/

noncomputable section
open Function Set Filter Topology Complex
namespace Hilbert16.Flags.Layout
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} (L : Layout f l n)
  (a : α) (b : Fin (n+1) → ℂ → ℂ)

def targetZone (A B p : ℝ) (i : Fin (n+1)) : Set ℂ :=
  {z | L.FirstSector a b B 2 i z ∧ 0 ≤ (L.sideFn a b i A p z).re}

def targetCore (B : ℝ) (i : Fin (n+1)) (ε : ℝ) : Set ℂ :=
  {z | L.FirstSector a b B 2 i z ∧ ε ≤ L.rate a b i z.re * L.cosine a b i z}

def targetActive (A B p : ℝ) (i : Fin (n+1)) (ε : ℝ) : Set ℂ :=
  {z ∈ L.targetZone a b A B p i | ∀ j,i < j → z ∉ L.targetCore a b B j ε}

variable {L a b} {b' : Fin (n+1) → ℂ → ℂ} {z : ℂ} {A B U p : ℝ}

namespace Matches
variable (h : L.Matches b b' z)
include h

theorem symm : L.Matches b' b z :=
  ⟨fun i hi => (h.target i hi).symm,fun i hi => (h.center i hi).symm,
    fun i hi => by obtain ⟨v,hv,hw⟩ := h.speed i hi; exact ⟨v,hw,hv⟩⟩

theorem side (i : Fin (n+1)) : L.sideFn a b i A p z = L.sideFn a b' i A p z := by
  simp only [sideFn,h.path]

variable (D : L.TestPath a b A B U p) (hu : -B ≤ z.re)
include D hu

theorem rates (i : Fin (n+1)) : L.rate a b i z.re = L.rate a b' i z.re := by
  refine h.rate i (fun j hj _ => ?_)
  have ht := (D.geo i).strip z.re (by linarith) 0 (by
    rw [abs_zero]; exact div_nonneg (by norm_num) (D.rate_pos i hu).le)
  simpa only [point_zero] using ht.2 j hj

theorem sector (i : Fin (n+1)) : z ∈ D.sector i ↔ L.FirstSector a b' B 2 i z := by
  simp only [TestPath.sector,mem_ofPred_eq,FirstSector,h.rates D hu,h.path]

theorem zone (i : Fin (n+1)) : z ∈ D.zone i ↔ z ∈ L.targetZone a b' A B p i := by
  unfold targetZone
  rw [mem_ofPred_eq,← h.side,← h.sector D hu]
  exact ⟨fun hz => ⟨D.zone_sector _ hz,D.zone_buffer hz⟩,fun hz => (D.zone_iff hz.1).mpr hz.2⟩

theorem core (i : Fin (n+1)) {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1) :
    z ∈ D.core i ε ↔ z ∈ L.targetCore a b' B i ε := by
  rw [D.core_iff he,h.sector D hu]
  simp only [targetCore,mem_ofPred_eq,TestPath.margin,cosine,h.rates D hu,h.path]

theorem collar (i : Fin (n+1)) (ε : ℝ) :
    z ∈ L.goodCollar a b i ε ↔ z ∈ L.goodCollar a b' i ε := by
  simp only [goodCollar,mem_ofPred_eq,cosine,h.rates D hu,h.path]

theorem annulus (i : Fin (n+1)) :
    z ∈ D.annulus i ↔ z ∈ L.targetZone a b' A B p i ∧
      ∀ j,i < j → 1/4 ≤ |z.im| * L.rate a b' j z.re := by
  simp only [TestPath.annulus,mem_ofPred_eq,TestPath.breadth,h.zone D hu,h.rates D hu]

omit h D hu in
theorem active {β : Type} {m : Filter β} (T : L.Moving m A B U p) (x : β)
    (h : L.Matches (T.b x) b' z) (hu : -B ≤ z.re) (i : Fin (n+1)) {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1) :
    z ∈ T.active i ε x ↔ z ∈ L.targetActive (T.a x) b' A B p i ε := by
  simp only [Moving.active,Moving.zone,Moving.core,mem_ofPred_eq,h.zone (T.D x) hu,
    h.core (T.D x) hu _ he,targetActive]

end Matches
end Hilbert16.Flags.Layout

