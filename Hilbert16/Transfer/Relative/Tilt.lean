module

public import Hilbert16.Transfer.Relative.Changes

@[expose] public section

/-! A positive increment realizing the multiplicative
change of slope along every admissible test. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {J K : Set Y} {A B U p : ℝ}
open scoped Classical
namespace SmallSlope
variable {r i : Fin (n+1)} {V : L.View bg J r} {I : Type*} {M : Cluster.Letters I}
  {F : Cluster.Family M J} (P : SmallSlope V F)
variable {β : Type} {m : Filter β} [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y}
open Cluster (PhaseLimit)
open Cluster.Residue (Grid)
variable {t : Fin (n+1)}


open Moving
variable {q : Fin (n+1)} {a b : ℕ}


def perturb (i : Fin (n+1)) (x : Point n Y) :=
  increment P.E P.s i P.σ x*
    (((P.D.partialUnit r P.ρ i x)⁻¹*P.D.partialUnit r P.ρ (prev i) x)*(P.E.partialUnit P.s P.σ (prev i) x)⁻¹) +
  increment P.D r i P.ρ x*((-1:ℂ)*(P.D.partialUnit r P.ρ i x)⁻¹)

lemma perturb_positive (i) : (P.book i).Positive J (L.proper bg) (P.perturb i) := by
  have hk : prev i ≤ i := Nat.sub_le _ _
  have he := (P.partial_plain P.E P.σ P.dep P.lt.le hk).inv (by simp [P.slow.ne'])
  have hd := (P.partial_plain P.D P.ρ V.dep le_rfl (le_refl i)).inv (by simp [P.rate.ne'])
  have hd' := P.partial_plain P.D P.ρ V.dep le_rfl hk
  exact ((P.increment_positive P.E P.dep P.lt.le P.σ).mul ((hd.mul hd').mul he)).add
    ((P.increment_positive P.D V.dep le_rfl P.ρ).mul ((Catalogue.Plain.const (-1)).mul hd))

lemma perturb_eq {x : Point n Y} (he : P.E.partialUnit P.s P.σ (prev i) x ≠ 0)
    (hd : P.D.partialUnit r P.ρ i x ≠ 0) (hd' : P.D.partialUnit r P.ρ (prev i) x ≠ 0) :
    P.slopeAt t (prev i) x * (1+P.perturb i x) = P.slopeAt t i x := by
  have h : P.unitAt (prev i) x * (1+P.perturb i x) = P.unitAt i x := by
    simp only [unitAt,Pi.div_apply,perturb,increment,Pi.sub_apply]
    field_simp; ring
  unfold slopeAt spinRate
  rw [← h]
  ring

variable {P} (ht : P.Saturated t) (h : T.Inputs bg J K ord) (hs : P.Prepared A) (hi : i < r)
include ht h hs hi

lemma Saturated.perturb : ∀ᶠ x in T.points 0 (T.annulus i),
    T.eval ord (P.slopeAt t (prev i)) x * (1+T.eval ord (P.perturb i) x) = T.eval ord (P.slopeAt t i) x := by
  have hk : prev i ≤ i := Nat.sub_le _ _
  have he := ht.partialUnit h hi hs.1.1 hs.2.1 hk P.E P.σ P.dep le_rfl P.lt.le (hs.2.2 _)
  have hd (q) (hq : q ≤ i) := ht.partialUnit h hi hs.1.1 hs.2.1 hq P.D P.ρ V.dep P.lt.le le_rfl (hs.2.2 _)
  have hv : (P.ρ:ℂ) ≠ 0 := by simp [P.rate.ne']
  filter_upwards [he.value.eventually_ne (by simp [P.slow.ne'] : (P.σ:ℂ) ≠ 0),
    (hd _ le_rfl).value.eventually_ne hv,(hd _ hk).value.eventually_ne hv] with x he hd hd'
  exact P.perturb_eq he hd hd'

end SmallSlope
end Hilbert16.Flags.Layout
