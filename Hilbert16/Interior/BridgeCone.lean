module

public import Hilbert16.Interior.BridgeCoefficients

@[expose] public section

/-! # Structural coefficient maps and strict margins of the two-rate cone -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Interior.Bridge
open Dulac TwoClock
variable {Q X Y : Type}
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {U : Set X} {m n : ℕ}

theorem Code.rates (R : Rates n) {p : X → Plane} {a : X → Amplitudes n} {k : X → ℝ}
    (ha : Formula U a) (hk : Formula U k) (hp : Formula U p) :
    Formula U (fun x => R.coeff (a x) (k x) (p x)) :=
  Code.pi fun i => (ha.proj i).mul (Code.wave _ ((Code.const _).add ((Code.const _).mul hk)) (hp.peak _))

theorem Margins.product {A : Domain X} {B : Domain Y} (hA : Margins A) (hB : Margins B) :
    Margins (TwoClock.product A B) := (hA.pull Code.first).both (hB.pull Code.second)

variable (C : Cone m n)

theorem cone_coeff : Formula univ (C.coeff (Q := Q)) := by
  let V := Info Q m n × Plane
  have hk : Formula univ (fun x : V => x.1.2.2) := Code.first.snd.snd
  have hL : Formula univ (fun x : V => x.2.2-x.2.1) := Code.second.snd.sub Code.second.fst
  exact (Code.first.fst.fst.pair (Code.rates C.slow Code.first.fst.snd hk Code.second)).pair
    ((Code.rates C.fast Code.first.snd.fst hk Code.second).pair (hL.pair (hk.mul hL)))

theorem rate_speed (R : Rates n) (i : Fin n) (U : Set Plane) : Formula U (fun p => R.speed p i) :=
  ((Code.const _).mul Code.first).add ((Code.const _).mul Code.second)

theorem Margins.region : Margins C.region := by
  unfold Cone.region
  apply Margins.both
  · exact ((whole.restrict Code.first).restrict (Code.second.sub ((Code.const _).mul Code.first))).restrict
      (((Code.const _).mul Code.first).sub Code.second)
  exact (all (fun i => whole.restrict (rate_speed C.slow i _))).both
    (all fun i => whole.restrict ((rate_speed C.fast i _).sub ((Code.const _).mul Code.first)))

theorem Margins.cone {O : Domain Q} (h : Margins O) (d δ : ℝ) : Margins (C.domain O d δ) :=
  ((h.product (amplitudes d)).product ((amplitudes δ).product (region C))).product (whole.window Code.var)

end Hilbert16.Interior.Bridge

