module

public import Hilbert16.Interior.LinkTwin

@[expose] public section

/-! # Joining and separating the slow and fast variables -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Interior.Links.Twin
open Dulac TwoClock
variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {m n : ℕ} {D : Cone m n} (U : Units D)

abbrev Coord (Q : Type) (m n : ℕ) := Dual.RealKey Q (Ix m n)
abbrev Arg (Q : Type) (m n : ℕ) := KernelArg (Q × Amplitudes m) n

def separate : Coord Q m n →L[ℝ] Arg Q m n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => ((y.1,y.2.1 ∘ Sum.inl),y.2.1 ∘ Sum.inr,y.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def join : Point Q m n →L[ℝ] Coord Q m n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (x.1.1.1,Sum.elim x.1.1.2 x.1.2.1,x.2)
      map_add' := by
        intro x y; exact Prod.ext rfl (Prod.ext (funext fun i => by cases i <;> rfl) rfl)
      map_smul' := by
        intro c x; exact Prod.ext rfl (Prod.ext (funext fun i => by cases i <;> rfl) rfl) }

abbrev L : Point Q m n →L[ℝ] ℝ := Relax.L
abbrev W : Point Q m n →L[ℝ] ℝ := Relax.W
def scaled : Point Q m n →L[ℝ] ℝ := U.s • W

variable (f : Arg Q m n → ℝ) (p : Q)

abbrev Joint := Dual.Equation (coordinates Q) (profile U) (f ∘ separate) p U.A

theorem joint (h : AnalyticAt ℝ f ((p,0),0,0)) : Nonempty (Joint U f p) :=
  Dual.equation _ _ _ _ _ U.positive (h.comp_of_eq ((separate : Coord Q m n →L[ℝ] _).analyticAt (p,0,0)) rfl)

theorem joined {x : Point Q m n} (hL : L x ≠ 0) (t : ℝ) :
    Dual.rates (profile U) (join x).2.1 (scaled U x/L x) (L x) t =
      Sum.elim (D.slow.val x.1.1.2 x.1.2.2 t) (D.fast.val x.1.2.1 x.1.2.2 t) := by
  funext i
  have he {k : ℕ} (T : Rates k) (j) : Interior.layer (T.left j) (Dual.rate (T.α j,T.β j/U.s) (scaled U x/L x)) (L x) t =
      Interior.layer (T.left j) 1 (T.speed x.1.2.2 j) t := by
    have hh := speed U T x.1.2.2 hL j
    change Dual.rate (T.α j,T.β j/U.s) (scaled U x/L x)*(L x) = _ at hh
    simp only [Interior.layer,one_mul,hh]
  cases i with
  | inl i =>
    have hh := he D.slow i
    rw [(U.pure i).1] at hh
    exact congrArg (x.1.1.2 i * ·) hh
  | inr i => exact congrArg (x.1.2.1 i * ·) (he D.fast i)

theorem erased (a : Amplitudes m) (b : Amplitudes n) :
    Dual.drop (profile U) (Sum.elim a b) = Sum.elim a (0:Amplitudes n) := by
  funext i
  cases i <;> simp [Dual.drop,profile]

theorem coupled {x : Point Q m n} (hL : L x ≠ 0) (t z : ℝ) :
    D.kernel.field f (x.1,t,z) =
      Dual.field (profile U) (f ∘ separate) (join x) (scaled U x/L x) (L x) t z := by
  unfold Dual.field
  rw [joined U hL]
  dsimp only
  rw [erased]
  simp only [profile,Dual.rate,Prod.fst_zero,Prod.snd_zero,zero_mul,add_zero,sub_zero,
    Residual.field,Cone.kernel]
  rfl

end Hilbert16.Interior.Links.Twin
