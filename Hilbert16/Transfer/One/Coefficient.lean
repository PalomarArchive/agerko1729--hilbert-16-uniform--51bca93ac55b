module

public import Hilbert16.Transfer.One.Intermediate

@[expose] public section

/-! On each intermediate band the smoothed coefficients have
the allowed defect costs. Passing a scale above the logarithmic
child peels exactly one affine factor. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}


open Transfer
variable {r : Fin (n+1)} {M C ρ γ : ℝ} {c : Fin (n+1) → ℝ}
  {g : One.Columns (β × ℂ)} {E : ℕ → One.Cutoff ρ} {v u : ℕ}

structure Ordinary (G : β × ℂ → ℂ) (g : One.Columns (β × ℂ))
    (E : ℕ → One.Cutoff ρ) (C : ℝ) (O : β → Set ℂ) (k : ℕ) : Prop where
  bound : ∀ᶠ x in T.points k O, ‖G x‖ ≤ C
  hol : ∀ᶠ x in T.points k O, AnalyticAt ℂ (sectionAt x.1 G) x.2
  coeff : One.Bounded (T.points k O) E g
  analytic : ∀ v u, u ≤ v → ∀ᶠ x in T.points k O, ∀ j, AnalyticAt ℂ (sectionAt x.1 (g v u j)) x.2

lemma Ordinary.restrict {T : L.Moving m A B U p} (hg : T.Ordinary G g E C O k)
    (hh : T.points h P ≤ T.points k O) : T.Ordinary G g E C P h :=
  ⟨hg.bound.filter_mono hh,hg.hol.filter_mono hh,
    fun v u hu => (hg.coeff v u hu).filter_mono hh,fun v u hu => (hg.analytic v u hu).filter_mono hh⟩

def bandRow (c : Fin (n+1) → ℝ) (r i : Fin (n+1)) (γ : ℝ) (G : β × ℂ → ℂ)
    (E : ℕ → One.Cutoff ρ) (g : One.Columns (β × ℂ)) (v : ℕ) : β × ℂ → ℂ :=
  let Q := T.action c r ρ G
  One.child γ (T.layer c (Finset.Iic i)+G) Q (One.smooth E (T.modulus r) Q g) v

lemma iio_prev (hi : i ≠ 0) : Finset.Iio i = Finset.Iic (prev i) := by
  ext j
  simp only [Finset.mem_Iio,Finset.mem_Iic]
  exact ⟨le_prev,fun h => h.trans_lt (prev_lt hi)⟩

lemma peel (hi : i ≠ 0) :
    T.bandRow c r i γ G E g v =
      Expansion.weight (T.Z i) (-((v:ℝ)*γ*c i)) * T.bandRow c r (prev i) γ G E g v := by
  have ht : Finset.Iic i = insert i (Finset.Iio i) := by
    ext j
    simp only [Finset.mem_Iic,Finset.mem_insert,Finset.mem_Iio]
    exact le_iff_eq_or_lt
  dsimp only [bandRow,One.child]
  rw [← mul_assoc]
  congr 1
  ext x
  simp only [Expansion.weight,Pi.mul_apply,Pi.add_apply,← Complex.exp_add,
    layer,ht,Finset.sum_insert (by simp : i ∉ Finset.Iio i),← iio_prev hi,
    Complex.ofReal_neg,Complex.ofReal_mul]
  congr 1
  ring

variable {T} [l.NeBot] [m.NeBot]
namespace Intermediate
variable (H : T.Intermediate c r i M)
include H

lemma regular_column (hρ : 0 < ρ) (hg : T.Ordinary G g E C (T.zone i) k) (hu : u ≤ v) :
    T.Regular i k (T.zone i) (One.smooth E (T.modulus r) (T.action c r ρ G) g v u) := by
  let Q := T.action c r ρ G
  let D := E v
  have hs := H.shape hρ hg.bound
  have hb := D.terms hρ (H.large k) (hs.mono fun _ h => h.1) (hg.coeff _ _ hu)
  refine T.gevrey_regular (g := One.Cutoff.term Q (g v u)) H.dep H.lower H.upper H.holo D.pos D.prefactor
    (div_nonneg D.base (half_pos hρ).le) D.small ?_
  filter_upwards [hs,H.analytic hg.hol ρ,hg.analytic _ _ hu,hb] with x hs ha hh hb j _
  have hn : Q x ≠ 0 := norm_pos_iff.mp ((mul_pos (half_pos hρ) (Real.exp_pos _)).trans_le hs.1)
  exact ⟨(hh j).div (ha.pow j) (pow_ne_zero j hn),hb j⟩

theorem regular_row (hρ : 0 < ρ) (hg : T.Ordinary G g E C (T.zone i) k) (v : ℕ) :
    T.Regular i k (T.zone i) (T.bandRow c r i γ G E g v) := by
  have hw := T.charge_regular (S := Finset.Iic i) c H.pos (fun _ hj _ => Finset.mem_Iic.mp hj)
    hg.hol hg.bound (-((v:ℝ)*γ))
  refine hw.mul (Regular.sum ?_ ((T.re_large i k).eventually_ge_atTop 0))
  intro u hu
  have hu := Nat.le_of_lt_succ (Finset.mem_range.mp hu)
  exact (H.regular_column hρ hg hu).multiply ((H.analytic hg.hol ρ).mono fun _ h => h.pow u)
    ((H.growth hρ hg.bound).pow u)

end Intermediate
end Hilbert16.Flags.Layout.Moving

