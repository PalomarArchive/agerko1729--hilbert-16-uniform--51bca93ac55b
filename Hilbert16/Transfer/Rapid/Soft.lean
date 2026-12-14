module

public import Hilbert16.Transfer.Rapid.Base

@[expose] public section

/-! Smooth truncation at the turning height, retaining
both slow arguments as ordinary analytic inputs. -/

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

open Cluster.Rapid
variable {I' : Type*} {M' : Cluster.Letters I'} {F' : Cluster.Family M' J}
  {C D : ℝ}
open Gevrey Relative
variable {δ : ℝ} {o : Prop} {g : Y → ℂ}


variable (S : Scheme F' P.R.ω)

def rapidJet (a k : ℕ) (x : Point n Y) := S.jetPacket a k (P.baseAt x)
def rapidSoft (t q : Fin (n+1)) (δ : ℝ) (a : ℕ) := cutoff t δ (P.scaled t q (P.rapidJet S a))

omit [m.NeBot] in
lemma rapidSoft_eq (x : β × ℂ) : T.eval ord (P.rapidSoft S t q δ a) x =
    approx (δ*T.modulus t x) (S.jetPacket a) (T.eval ord (P.slopeAt t q) x,P.baseAt (T.point ord x)) := by
  rw [T.modulus_eq]; rfl

variable {P} (ht : P.Saturated t) (hB : P.Window t C) (hh : P.s ≤ i) (hk : L.child t ≤ i) (hu : i < t) (hq : q ≤ i)
include S ht hB hh hk hu hq

lemma Saturated.rapid_columns : P.Coefficients t i (P.scaled t q (P.rapidJet S a))
    (4*S.budget a 0) (S.speed*C) := by
  let X := S.column a
  intro β m _ A B U p T ord K h hs
  filter_upwards [ht.window hB h hs.1 (hu.trans ht.lt) hq,ht.slope_hol h hs.1 (hu.trans ht.lt) hk hq,
    base_hol h hs.1 hh,base_mem S h hs.1 hh a] with x hx hz hd hy j
  exact ⟨((X.hol j _ hy).comp_of_eq hd rfl).mul (hz.pow j),
    X.bound_at hx hy (Real.exp_pos _) j⟩

variable (hδ : Room S.speed C δ t.val)
include hδ

lemma Saturated.rapid_soft_limit (hz : a=0) : P.Converges i (P.rapidSoft S t q δ a) S.origin := by
  subst a
  let X := S.column 0
  intro β m _ A B U p T ord K h hs
  refine ht.limit_cutoff hk hu (ht.rapid_columns (a := 0) S hB hh hk hu hq) hδ.pos X.pref
    (mul_nonneg X.base hB.1.le) hδ.one ?_ T h hs
  intro β m _ A B U p T ord K h hs k h₀ y hy ho
  have hp := (X.hol 0 (0,y) ⟨by simp,by simp,h.subset hy⟩).continuousAt.tendsto.comp
    (((amps_zero h hs.1 hh).mono_left h₀).prodMk_nhds ho)
  rw [S.at_origin] at hp
  refine hp.congr' (.of_forall fun x => ?_)
  simp [eval,rapidJet,scaled]; rfl

variable [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

lemma Saturated.rapid_soft_valid (a : ℕ) : P.Valid i (P.rapidSoft S t q δ a) := by
  let X := S.column a
  intro β m _ A B U p T ord K h hs
  exact ht.valid_cutoff hk hu (ht.rapid_columns (a := a) S hB hh hk hu hq) hδ.pos X.pref (mul_nonneg X.base hB.1.le) hδ.one T h hs

end SmallSlope
end Hilbert16.Flags.Layout
