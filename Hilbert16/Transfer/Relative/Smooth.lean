module

public import Hilbert16.Transfer.Freeze.Spin
public import Hilbert16.Transfer.Relative.Scale

@[expose] public section

/-! The truncated relative column is smooth and centered at all
levels between a turning coordinate and its first child. -/

noncomputable section
namespace Hilbert16.Flags.Layout

open Transfer Generated Set Filter Topology
variable {α : Type} {l : Filter α} {f : Frame α} {n : ℕ} {L : Layout f l n}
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

open Relative
variable {S : ℂ × Y → ℂ} {G : ℕ → Y → ℂ}

open Gevrey
variable {δ B' d : ℝ}

variable {H : ℕ → Point n Y → ℂ} {C K' : ℝ}


def columns (t q : Fin (n+1)) (G : ℕ → Y → ℂ) := P.scaled t q (fun j x => G j x.2)

variable {P} (ht : P.Saturated t) (hB : P.Window t B') (hi : L.child t ≤ i)
  (hu : i < t) (hq : q ≤ i) (X : Column J G)
include ht hB hi hu hq X

lemma Saturated.columns : P.Coefficients t i (P.columns t q G) X.C (X.K*B') := by
  intro β m _ A B U p T ord K h hs
  have hh := hu.trans ht.lt
  filter_upwards [ht.window hB h hs.1 hh hq,ht.slope_hol h hs.1 hh hi hq,
    (h.band.higher (Fin.zero_le i)).mem.filter_mono (T.annulus_zone _ _)] with x hx hz hy j
  exact ⟨((X.hol j _ (h.subset hy)).comp_of_eq analyticAt_snd rfl).mul (hz.pow j),
    X.bound_at hx (h.subset hy) (Real.exp_pos _) j⟩

variable (hδ : Room X.K B' δ i.val)
include hδ

lemma Saturated.converges_smooth : P.Converges i (P.smoothAt t q δ G) (G 0) := by
  refine ht.limit_cutoff hi hu (ht.columns hB hi hu hq X) hδ.pos X.pref (mul_nonneg X.base hB.1.le) hδ.one ?_
  intro β m _ A B U p T ord K h hs k h₀ y hy ho
  have he : T.eval ord (P.columns t q G 0) = G 0 ∘ ord := by
    funext x; simp [eval,SmallSlope.columns,scaled]; rfl
  rw [he]; exact (X.hol 0 _ (h.subset hy)).continuousAt.tendsto.comp ho

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

lemma Saturated.valid_smooth : P.Valid i (P.smoothAt t q δ G) :=
  ht.valid_cutoff hi hu (ht.columns hB hi hu hq X) hδ.pos X.pref (mul_nonneg X.base hB.1.le) hδ.one

omit hδ hi hu hq in
lemma Saturated.collect_smooth (hδ : Room X.K B' δ (L.child t).val) (hq : q ≤ L.child t) :
    P.Supports (P.smoothAt t q δ G) (L.child t).isLt True (G 0) := by
  have hu := L.child_lt ht.dep
  have hh : P.Coefficients t (L.child t) (P.columns t q G) X.C (X.K*B') := ht.columns hB le_rfl hu hq X
  exact supports_collect (fun _ hs => ht.freezing_smooth hs hB le_rfl hu hq X hδ) (ht.valid_smooth hB le_rfl hu hq X hδ)
    (fun _ => ht.converges_smooth hB le_rfl hu hq X hδ) (L.coeff_pos ht.dep)
    (ht.collect_cutoff hδ.pos X.pref (mul_nonneg X.base hB.1.le) hδ.one hh)
    (ht.shifted le_rfl hq (fun j => .ord (X.hol j)))

end SmallSlope
end Hilbert16.Flags.Layout
