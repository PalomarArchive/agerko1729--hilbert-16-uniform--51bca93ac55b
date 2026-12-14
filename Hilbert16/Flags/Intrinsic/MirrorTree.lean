module

public import Hilbert16.Flags.MirrorLayer
public import Hilbert16.Flags.CentralBranch
public import Hilbert16.Flags.Intrinsic.MirrorSeries

@[expose] public section

/-! Reflection reverses the two lateral coefficients. A symmetric
mean leaves real reads fixed and gives an equivariant pivot at
every intermediate level. -/

noncomputable section
open Function Set Filter Topology
open scoped ComplexConjugate
namespace Hilbert16.Transfer.Tree
open Flags Layout
variable {ι : Type} {n q : ℕ} (a b : ℂ)

def reflectMix : {q : ℕ} → Tree n (ι→ℂ) q → Tree n (ι→ℂ) q
  | 0,.pair F => .pair fun s y => a*F s y+b*conj (F (!s) (star y))
  | _+1,.step F S H => .step (fun x => a*F x+b*conj (F (star x))) S (fun t => reflectMix (H t))

variable (D : Tree n (ι→ℂ) (q+1)) (E : Tree n (ι→ℂ) q)

abbrev pilot := E.reflectMix (1/2) (1/2)
abbrev reflected := E.reflectMix 0 1

@[simp] lemma reflectMix_support : (D.reflectMix a b).support = D.support := by cases D;rfl

@[simp] lemma reflectMix_next (t) : (D.reflectMix a b).next t = (D.next t).reflectMix a b := by cases D;rfl

lemma reflectMix_root : (D.reflectMix a b).root = fun x => a*D.root x+b*conj (D.root (star x)) := by cases D;rfl

lemma sign_star (x : Point n (ι→ℂ)) (h : (x.1 0).im ≠ 0) : sign (star x) = !(sign x) := by
  change decide (0 ≤ -(x.1 0).im) = !(decide (0 ≤ (x.1 0).im))
  rcases lt_or_gt_of_ne h with h|h
  · simp [h.le,h.not_ge]
  simp [h.le,h.not_ge]

theorem reflectMix_at (x : Point n (ι→ℂ)) (h : q=0 → (x.1 0).im ≠ 0) :
    (E.reflectMix a b).root x = a*E.root x+b*conj (E.root (star x)) := by
  cases E with
  | step => rfl
  | pair F =>
    change _ = a*F (sign x) x.2+b*conj (F (sign (star x)) (star x.2))
    rw [sign_star _ (h rfl)];rfl

@[simp] theorem reflectMix_zero : (0 : Tree n (ι→ℂ) q).reflectMix a b = 0 := by
  induction q with
  | zero => rw [zero_tip,reflectMix];congr 1;funext _ _;simp
  | succ q ih => rw [zero_step,reflectMix,ih];congr 1;funext _;simp

variable {D E} {J K : Set (ι→ℂ)}
theorem Legal.reflectMix [Fintype ι] (h : E.Legal J) (hK : K ⊆ J) (hs : MapsTo star K J) :
    (E.reflectMix a b).Legal K := by
  induction E with
  | pair F =>
    intro t x hx
    exact (analyticAt_const.mul (h t _ (hK hx))).add
      (analyticAt_const.mul (Complexify.analytic_star (h (!t) _ (hs hx))))
  | step F S H ih =>
    exact ⟨fun t ht => by change (H t).reflectMix a b = 0;rw [h.1 t ht,reflectMix_zero],fun t => ih t (h.2 t)⟩

theorem Clean.reflectMix (h : E.Clean) : (E.reflectMix a b).Clean := by
  induction E with
  | pair F =>
    change F false = F true at h
    change (fun y => a*F false y+b*conj (F true (star y))) = fun y => a*F true y+b*conj (F false (star y))
    rw [h]
  | step F S H ih => exact ⟨h.1,ih 0 h.2⟩

lemma Clean.reflectMix_value (h : E.Clean) :
    (E.reflectMix a b).centerValue = fun x => a*E.centerValue x+b*conj (E.centerValue (star x)) := by
  induction E with
  | pair F =>
    change F false = F true at h
    change (fun x => a*F true x+b*conj (F false (star x))) = _
    rw [h];rfl
  | step F S H ih => exact ih 0 h.2

variable (E)
theorem reflectMix_branch {k : ℕ} (hk : k ≤ q) :
    (E.reflectMix a b).centralBranch k = (E.centralBranch k).reflectMix a b := by
  induction q with
  | zero =>
    have : k=0 := by omega
    subst k;rw [centralBranch_self,centralBranch_self]
  | succ q ih =>
    by_cases he : k=q+1
    · subst k;rw [centralBranch_self,centralBranch_self]
    rw [centralBranch_step _ (by omega),centralBranch_step E (by omega),reflectMix_next]
    exact ih (E.next 0) (by omega)

variable (U : Tree n (ι→ℂ) (n+1)) (i : Fin (n+1))

theorem reflectMix_row : (U.reflectMix a b).centerRow i = fun x =>
    a*U.centerRow i x+b*conj (U.centerRow i (star x)) := by
  rw [← centralBranch_row,reflectMix_branch _ _ _ i.isLt,reflectMix_root,centralBranch_row]

theorem pilot_row (x : Point n (ι→ℂ)) : U.pilot.centerRow i (mirrorSample x) = conj (U.pilot.centerRow i x) := by
  change U.pilot.centerRow i (star x) = _
  rw [pilot,reflectMix_row]
  simp [map_ofNat,add_comm]

theorem pilot_layers (y : ι→ℝ) : RealLayers U.pilot y :=
  .of_forall fun t u i => U.pilot_row i (u,t)

theorem pilot_read (x : Point n (ι→ℂ)) (z : ℝ) (hx : star x=x) (he : U.root x = z) : U.pilot.root x = z := by
  rw [pilot,reflectMix_root]
  simp only [hx,he,Complex.conj_ofReal]
  ring

end Hilbert16.Transfer.Tree
