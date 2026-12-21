import ColdStartV13.ClockScheduledRetainedColumn
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! The actual varying momentum column: local reduction varies precisely one
physical labeled G slot; initial interpolation varies the length itself.
The spare changes to preserve total length. -/
namespace ColdStartV13.VisitCoefficientPhysicalPath
open Finset Real Set Filter
open ColdStartV13.ClockScheduledRetainedColumn ColdStartV13.VisitGaussianDirection
open ColdStartV13.VisitProjectionWeights ColdStartV13.ClockScheduledPathRenderer
open scoped Topology
noncomputable section
variable {n : ℕ}
def mass (a : Fin n→ℝ) := ∑ i, a i^2
def dot (a b : Fin n→ℝ) := ∑ i, a i*b i
def full (β : ℝ) (a : Fin n→ℝ) : Fin (n+1)→ℝ := Fin.lastCases (√(β^2-mass a)) a
def tangent (β : ℝ) (a b : Fin n→ℝ) : Fin (n+1)→ℝ :=
  Fin.lastCases (-(dot a b)/(√(β^2-mass a))) b

theorem fixed_norm (β : ℝ) (a : Fin n→ℝ) (h : mass a≤β^2) : mass (full β a)=β^2 := by
  unfold mass full
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc,Fin.lastCases_last,Real.sq_sqrt (sub_nonneg.mpr h)]
  unfold mass
  ring

theorem tangent_deriv {a : ℝ→Fin n→ℝ} (b : Fin n→ℝ) {t β : ℝ}
    (hb : ∀ i, HasDerivAt (fun s => a s i) (b i) t)
    (ht : mass (a t)<β^2) (i : Fin (n+1)) :
    HasDerivAt (fun s => full β (a s) i) (tangent β (a t) b i) t := by
  induction i using Fin.lastCases with
  | cast i => simpa only [full,tangent,Fin.lastCases_castSucc] using hb i
  | last =>
    have h := HasDerivAt.fun_sum (u:=univ) (fun i _ => (hb i).pow 2)
    have h' : HasDerivAt (fun s => mass (a s)) (2*dot (a t) b) t := by
      simpa only [mass,dot,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_assoc,mul_sum,Pi.pow_apply] using h
    have hq := (h'.const_sub (β^2)).sqrt (sub_pos.mpr ht).ne'
    simp only [full,tangent,Fin.lastCases_last]
    apply hq.congr_deriv
    field_simp [(sqrt_pos.mpr (sub_pos.mpr ht)).ne']

theorem tangent_mass (β : ℝ) (a b : Fin n→ℝ) (h : mass a≤β^2/2) :
    mass (tangent β a b)≤2*mass b := by
  have ha : 0≤mass a := sum_nonneg fun _ _ => sq_nonneg _
  have hb : 0≤mass b := sum_nonneg fun _ _ => sq_nonneg _
  have hcs : (dot a b)^2≤mass a*mass b := sum_mul_sq_le_sq_mul_sq univ a b
  unfold tangent mass
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc,Fin.lastCases_last,div_pow, even_two.neg_pow]
  change mass b + (dot a b)^2/(√(β^2-mass a))^2 ≤ 2*mass b
  rw [Real.sq_sqrt (show 0≤β^2-mass a by linarith)]
  by_cases hz : 0<β^2-mass a
  · have hdiv := (div_le_iff₀ hz).mpr (hcs.trans (by nlinarith [mul_le_mul_of_nonneg_right h hb] :
        mass a*mass b ≤ mass b*(β^2-mass a)))
    linarith
  · have h0 : β^2-mass a=0 := by linarith
    rw [h0,div_zero,add_zero]
    linarith

theorem bare_mass {p H : ℕ} (hp : 1≤p) (ζ : Reduction p H) : mass (bare p H ζ) ≤ 2 := by
  have he : (normFactor p H ζ)^2=mass (bare p H ζ) := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  exact he.ge.trans (norm_sq_bounds hp H ζ).2

def active {p H : ℕ} (j : Fin (size p H)) : Fin (Total p H) :=
  Fin.succ (Fin.castAdd (size p H) j)

theorem active_read {p H : ℕ} (ζ : Reduction p H) (j : Fin (size p H)) :
    bare p H ζ (active j)=reduced p H ζ j := by
  simp [bare,active]

def retained (p H : ℕ) (ζ : Reduction p H) (s : ℝ) (i : Fin (Total p H)) :=
  s*bare p H ζ i
def localRetained {p H : ℕ} (ζ : Reduction p H) (j : Fin (size p H)) (s θ : ℝ)
    (i : Fin (Total p H)) := if i=active j then θ*retained p H ζ s i else retained p H ζ s i
def localDirection {p H : ℕ} (ζ : Reduction p H) (j : Fin (size p H)) (s : ℝ)
    (i : Fin (Total p H)) := if i=active j then retained p H ζ s i else 0

theorem direction_mass {p H : ℕ} (hp : 1≤p) (ζ : Reduction p H) (j : Fin (size p H)) (s : ℝ) :
    mass (localDirection ζ j s)≤s^2 := by
  have hwt : (reduced p H ζ j)^2 ≤ 1 := by
    have had := bare_mass hp ζ
    change (∑ i, (bare p H ζ i)^2) ≤ 2 at had
    rw [bare_sq] at had
    have hone := Finset.single_le_sum (s:=univ) (f:=fun i => (reduced p H ζ i)^2)
      (fun _ _ => sq_nonneg _) (mem_univ j)
    linarith
  simp only [mass,localDirection,apply_ite (fun x : ℝ => x^2),zero_pow (by decide : (2:ℕ)≠0),
    sum_ite_eq',retained,active_read,mul_pow]
  rw [ite_eq_left (Finset.mem_univ _)]
  exact mul_le_of_le_one_right (sq_nonneg _) hwt

theorem retained_mass {p H : ℕ} (hp : 1≤p) (ζ : Reduction p H) (s : ℝ) :
    mass (retained p H ζ s)≤s^2*2 := by
  unfold mass retained
  simp only [mul_pow,← mul_sum]
  exact mul_le_mul_of_nonneg_left (bare_mass hp ζ) (sq_nonneg _)

theorem local_mass {p H : ℕ} (hp : 1≤p) (ζ : Reduction p H) (j : Fin (size p H)) (s θ : ℝ)
    (hθ : θ∈Icc (0:ℝ) 1) : mass (localRetained ζ j s θ) ≤ s^2*2 := by
  apply le_trans _ (retained_mass hp ζ s)
  apply sum_le_sum;intro i _
  unfold localRetained
  split_ifs with h
  · rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hθ.1 hθ.2)
  · exact le_rfl

theorem local_path {p H : ℕ} (hp : 1≤p) (ζ : Reduction p H) (j : Fin (size p H))
    {s θ β : ℝ} (hs : s∈Icc (0:ℝ) (1/16)) (hθ : θ∈Icc (0:ℝ) 1) (hβ : 1/2≤β^2) :
    let a := localRetained ζ j s θ
    let b := localDirection ζ j s
    mass (full β a)=β^2 ∧ mass (tangent β a b)≤2*s^2 ∧
    ∀ i,HasDerivAt (fun q => full β (localRetained ζ j s q) i) (tangent β a b i) θ := by
  intro a b
  have hbound : mass a≤1/128 := (local_mass hp ζ j s θ hθ).trans
    (by nlinarith [sq_nonneg (1/16-s),mul_nonneg hs.1 (sub_nonneg.mpr hs.2)])
  have ha : mass a<β^2 := by linarith
  refine ⟨fixed_norm β a ha.le,(tangent_mass β a b (by linarith)).trans
    (mul_le_mul_of_nonneg_left (direction_mass hp ζ j s) (by norm_num)),?_⟩
  apply tangent_deriv _ _ ha
  intro i
  unfold localRetained b localDirection
  split_ifs with hh
  · simpa only [one_mul] using (hasDerivAt_id' θ).mul_const (retained p H ζ s i)
  · exact hasDerivAt_const _ _

theorem initial_path {p H : ℕ} (hp : 1≤p) (ζ : Reduction p H) {s β : ℝ}
    (hs : s∈Icc (0:ℝ) (1/16)) (hβ : 1/2≤β^2) :
    let a := retained p H ζ s
    let b := bare p H ζ
    mass (full β a)=β^2 ∧ mass (tangent β a b)≤4 ∧
    ∀ i,HasDerivAt (fun q => full β (retained p H ζ q) i) (tangent β a b i) s := by
  intro a b
  have hbound : mass a≤1/128 := (retained_mass hp ζ s).trans
    (by nlinarith [sq_nonneg (1/16-s),mul_nonneg hs.1 (sub_nonneg.mpr hs.2)])
  have ha : mass a<β^2 := by linarith
  refine ⟨fixed_norm β a ha.le,(tangent_mass β a b (by linarith)).trans
    (by linarith [bare_mass hp ζ] : 2*mass b≤4),?_⟩
  apply tangent_deriv _ _ ha
  intro i
  simpa only [retained,b,one_mul] using (hasDerivAt_id' s).mul_const (bare p H ζ i)
def atReduction {p H : ℕ} (ζ : Reduction p H) (j : Fin (size p H))
    (θ : Icc (0:ℝ) 1) : Reduction p H := fun i =>
  if i=j then ⟨(θ:ℝ)*(ζ i:ℝ),mul_nonneg θ.2.1 (ζ i).2.1,
    (mul_le_mul_of_nonneg_right θ.2.2 (ζ i).2.1).trans (by simpa using (ζ i).2.2)⟩ else ζ i

/-- Every local intermediate array is literally the scheduled reduction,
without re-sampling any earlier block or changing another coefficient. -/
theorem local_is_reduction {p H : ℕ} (ζ : Reduction p H) (j : Fin (size p H))
    (θ : Icc (0:ℝ) 1) (s : ℝ) :
    localRetained ζ j s θ = retained p H (atReduction ζ j θ) s := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · have hz : (0 : Fin (Total p H)) ≠ active j := by
      intro he
      have hn := congrArg Fin.val he
      simp [active] at hn
    simp only [localRetained,ite_eq_right hz,retained,bare,Fin.cases_zero]
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) k
    · by_cases hl : l=j
      · subst l
        simp [localRetained,retained,bare,active,reduced,atReduction]
        ring
      · have hh : Fin.succ (Fin.castAdd (size p H) l) ≠ active j := by
          intro eq
          exact hl (Fin.ext (by simpa [active] using congrArg Fin.val eq))
        simp [localRetained,retained,bare,reduced,atReduction,hl,hh]
    · have hh : Fin.succ (Fin.natAdd (size p H) l) ≠ active j := by
        intro eq
        have hv := congrArg Fin.val eq
        simp only [active,Fin.val_succ,Fin.val_natAdd,Fin.val_castAdd] at hv
        omega
      simp only [localRetained,ite_eq_right hh,retained,bare,Fin.cases_succ,Fin.addCases_right]

theorem local_match_price {p H : ℕ} (hp : 1≤p) (ζ : Reduction p H) (j : Fin (size p H))
    (θ : Icc (0:ℝ) 1) {s : ℝ} (hs : s∈Ioo (0:ℝ) (1/16)) (i : Fin (Total p H)) :
    amplitude (normFactor p H (atReduction ζ j θ)) s * direction p H (atReduction ζ j θ) i =
      localRetained ζ j s θ i := by
  rw [local_is_reduction]
  exact length_coefficient hp H _ s hs i

theorem locally_fixed {a : ℝ→Fin n→ℝ} (b : Fin n→ℝ) {t β : ℝ}
    (hb : ∀ i, HasDerivAt (fun s => a s i) (b i) t) (ht : mass (a t)<β^2) :
    ∀ᶠ s in 𝓝 t, mass (full β (a s))=β^2 := by
  have hc : ContinuousAt (fun s => mass (a s)) t :=
    (HasDerivAt.fun_sum (u:=univ) (fun i _ => (hb i).pow 2)).continuousAt
  filter_upwards [hc.eventually (gt_mem_nhds ht)] with s hs
  exact fixed_norm β (a s) hs.le

end
end ColdStartV13.VisitCoefficientPhysicalPath
#print axioms ColdStartV13.VisitCoefficientPhysicalPath.local_path
#print axioms ColdStartV13.VisitCoefficientPhysicalPath.initial_path
#print axioms ColdStartV13.VisitCoefficientPhysicalPath.local_match_price
