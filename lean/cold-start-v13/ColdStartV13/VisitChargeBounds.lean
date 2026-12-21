import ColdStartV13.VisitChargedController

/-!
# Charge of the packed arithmetic across actual visits

The accounting here bounds the tape of the recursive runner itself.
Lookup costs use the size of the finite packed blocks, while the
prep cost is the verified scheduled bound on the same actual state.
-/

namespace ColdStartV13.VisitChargeBounds

open Finset VisitArithmetic VisitController VisitPackedScope VisitRoutingArithmetic
open VisitChargedController VisitTableArithmetic VisitLocalKernel VisitDenseArithmetic
open VisitRuleArithmetic VisitGrid VisitScales VisitStorageBridge VisitScheduledKernel Precision

noncomputable section

def Sized {p d : ℕ} (cfg : PackedConfig p d) (B : ℕ) : Prop :=
  ∀ table ∈ cfg.scope, table.length ≤ B

theorem packedRoot_sized {p d : ℕ} (task : Task) (X Z : Vec d) (i : Clock p) :
    Sized (packedRoot task X Z i) (blockSize p) := by
  intro table hh
  simp only [packedRoot, List.mem_singleton] at hh
  subst table
  exact rootBlock_length_le X Z

theorem packedRefer_sized {p d B : ℕ} {cfg cfg' : PackedConfig p d} {a : Addr p}
    (h : Sized cfg B) (hh : (packedReferRun cfg a).value = some cfg') : Sized cfg' B := by
  simp only [packedReferRun, Exec.thenDo, Exec.pure] at hh
  cases hu : (scopeGetRun cfg.scope a).value with
  | none => simp [hu] at hh
  | some row =>
    simp only [hu, Option.map_some, Option.some.injEq] at hh
    subst cfg'
    exact h

theorem packedOutput_sized {p d B : ℕ} {cfg : PackedConfig p d} {new : PackedTable p d}
    (h : Sized cfg B) (hn : new.length ≤ B) (i : Clock p) :
    Sized (packedOutputRun cfg new i).value B := by
  intro tab ht
  simp only [packedOutputRun, Exec.thenDo, Exec.pure, List.mem_append, List.mem_singleton] at ht
  rcases ht with hh | rfl
  · exact h _ hh
  · exact hn

theorem callRef_count {p d B T : ℕ} (cfg : PackedConfig p d) (a : Addr p × ℝ)
    (run : PackedConfig p d → Exec (Result d)) (h : Sized cfg B)
    (hc : ∀ cfg', (packedReferRun cfg a.1).value = some cfg' → (run cfg').tape.length ≤ T) :
    (callRef run cfg a).tape.length ≤ 2*cfg.scope.length+6*B+T := by
  have hr := packedReferRun_count cfg a.1 B h
  simp only [callRef, Exec.thenDo, List.length_append]
  cases hh : (packedReferRun cfg a.1).value with
  | none => exact hr.trans (Nat.le_add_right _ _)
  | some cfg' =>
    simp only [Exec.pure, List.append_nil]
    exact Nat.add_le_add hr (hc _ hh)

private theorem p_le_order (p : ℕ) : p ≤ (2^p:ℕ) := by
  induction p with
  | zero => simp
  | succ p ih =>
    have hh : 0 < (2^p:ℕ) := by positivity
    rw [pow_succ]
    omega

private theorem output_weight_budget {p : ℕ} (i : Clock p) :
    (clenshawCurtisRun (2*p) (gridN p) i).tape.length ≤ 16*((2^p)^4:ℕ)^3 := by
  let M := (2^p:ℕ)
  let n := M^4
  have hm : 1 ≤ M := Nat.one_le_two_pow
  have hn : 1 ≤ n := Nat.one_le_pow _ _ hm
  have hMp : p ≤ M := p_le_order p
  have hn2 : n ≤ n^2 := Nat.le_self_pow (by decide) _
  have hn3 : n^2 ≤ n^3 := Nat.pow_le_pow_right hn (by decide)
  have hm2 : M^2 ≤ n := Nat.pow_le_pow_right hm (by decide)
  have hg : gridN p ≤ n := (Nat.sub_le ..).trans ((Nat.div_le_self ..).trans hm2)
  have hi : i.val ≤ n := (Nat.le_of_lt_succ i.isLt).trans hm2
  have hp : p ≤ n := (hMp.trans (Nat.le_self_pow (by decide) _)).trans hm2
  have ha : 6*gridN p*i.val ≤ 6*n^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hg) hi).trans_eq (by ring)
  have hb : gridN p*(6*gridN p*i.val+7) ≤ 13*n^3 := by
    have h1 : 6*gridN p*i.val+7 ≤ 13*n^2 := by nlinarith only [hn,hn2,ha]
    exact (Nat.mul_le_mul hg h1).trans_eq (by ring)
  have hfin : 3*(2*p)+gridN p*(6*gridN p*i.val+7)+i.val+9 ≤ 32*n^3 := by
    nlinarith only [hn,hp,hi,hb,hn2,hn3]
  exact (clenshawCurtisRun_cost_le _ _ _).trans (by
    -- Use stronger n≥16 once routing executes on the scheduled grid.
    by_cases hp0 : p = 0
    · subst p
      norm_num [gridN] at *; omega
    · have hm' : 2 ≤ M := by
        dsimp [M]
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ p by omega)
      have hn' : 16 ≤ n := Nat.pow_le_pow_left hm' 4
      have hd : 3*(2*p)+i.val+9 ≤ 3*n^3 := by nlinarith only [hn',hp,hi,hn2,hn3]
      change _ ≤ 16*n^3
      omega)

theorem callOut_count {p d T : ℕ} (cfg : PackedConfig p d) (new : PackedTable p d) (i : Clock p)
    (run : PackedConfig p d → Exec (Result d))
    (h : (run (packedOutputRun cfg new i).value).tape.length ≤ T) :
    (callOut run cfg new i).tape.length ≤ 16*((2^p)^4:ℕ)^3+6*new.length+T := by
  simp only [callOut, Exec.thenDo, Exec.pure, List.append_nil, List.length_append]
  have h1 := output_weight_budget i
  have h2 := packedOutputRun_count cfg new i
  omega

def numOutputs {p d : ℕ} (cfg : PackedConfig p d) : ℕ :=
  if cfg.task = .decode then 1 else (2^p)^2+1

theorem numOutputs_le {p d : ℕ} (cfg : PackedConfig p d) :
    numOutputs cfg ≤ (2^p)^2+1 := by
  unfold numOutputs
  split <;> omega

theorem chargedStep_count {p d Prep T : ℕ} (q L σ₂ : ℝ) (noise : Noise p d)
    (run : PackedConfig p d → Exec (Result d)) (cfg : PackedConfig p d)
    (hs : Sized cfg (blockSize p))
    (href : ∀ a c, a ∈ activeRefs cfg.row →
      (packedReferRun cfg a.1).value = some c → (run c).tape.length ≤ T)
    (hPrep : let refs := (activeRefs cfg.row).map (fun a => (callRef run cfg a).value)
      let G := readGain noise cfg.abstract
      let N := noise cfg.path .shift
      (packedPrepareRun q L σ₂ cfg refs N G).tape.length ≤ Prep)
    (hOut : let refs := (activeRefs cfg.row).map (fun a => (callRef run cfg a).value)
      let G := readGain noise cfg.abstract
      let N := noise cfg.path .shift
      let table := gridBlock (packedPrepareRun q L σ₂ cfg refs N G).value.2
      ∀ i, (run (packedOutputRun cfg table i).value).tape.length ≤ T) :
    (chargedStep q L σ₂ noise run cfg).tape.length ≤
      Prep+2*d+2+cfg.row.refs.length +
        (activeRefs cfg.row).length*(2*cfg.scope.length+6*blockSize p+T) +
        (numOutputs cfg)*(16*((2^p)^4:ℕ)^3+6*blockSize p+T) + 2*d*((2^p)^2+1)+2*d+2 := by
  let refs := (activeRefs cfg.row).map (fun a => (callRef run cfg a).value)
  let G := readGain noise cfg.abstract
  let N := noise cfg.path .shift
  let pre := packedPrepareRun q L σ₂ cfg refs N G
  let table := gridBlock pre.value.2
  have htB : table.length ≤ blockSize p := gridBlock_length_le _
  have hG := gainRun_count noise cfg.abstract
  have hN := loadVector_count .gaussian N
  have hr := mapRun_cost_le (callRef run cfg) (activeRefs cfg.row) _ (fun a ha =>
    callRef_count cfg a run hs (href a · ha ·))
  have hActive : (activeRun cfg.row.refs).value = activeRefs cfg.row := activeRun_exact _
  have hpre : pre.tape.length ≤ Prep := hPrep
  have hver : ∀ i : Clock p, (run (packedOutputRun cfg table i).value).tape.length ≤ T := hOut
  let W := 16*((2^p)^4:ℕ)^3+6*blockSize p+T
  have hOutSum :=
    mapRun_cost_le (callOut run cfg table) (List.finRange ((2^p)^2+1)) W (fun i _ =>
      (callOut_count cfg table i run (hver i)).trans (by unfold W; omega))
  by_cases dec : cfg.task = .decode
  · have hh := packedOutputRun_count cfg table 0
    have h0 := hver 0
    simp only [chargedStep, Exec.thenDo, Exec.pure, List.length_append, List.append_nil,
      gainRun_exact, loadVector_exact, hActive, activeRun_count, mapRun_exact, taskEqRun,
      List.length_cons, List.length_nil, decide_eq_true_eq, ite_eq_left dec, numOutputs, one_mul]
    dsimp only [pre, table, refs, G, N] at hN hpre hh h0 htB
    omega
  · have he := returnRun_count cfg.task cfg.row.speed G
      (mapRun (callOut run cfg table) (List.finRange ((2^p)^2+1))).value
    rw [mapRun_exact, List.length_map, List.length_finRange] at he
    rw [List.length_finRange] at hOutSum
    unfold W at hOutSum
    simp only [chargedStep, Exec.thenDo, Exec.pure, List.length_append, List.append_nil,
      gainRun_exact, loadVector_exact, hActive, activeRun_count, mapRun_exact, taskEqRun,
      List.length_cons, List.length_nil, decide_eq_true_eq, ite_eq_right dec, numOutputs]
    dsimp only [pre, table, refs, G, N] at hN hpre he hOutSum
    omega

theorem arithmetic_budget {d n R F B O Omax S : ℕ} (hd : 1 ≤ d) (hn : 4096 ≤ n)
    (hR : R ≤ 8*n^2) (hF : F ≤ R) (hB : B ≤ 8*n) (hS : S ≤ n)
    (hOm : Omax ≤ 2*n) (hO : O ≤ Omax) :
    d*n^6 + (R+F)*(2*S+6*B) + O*(16*n^3+6*B) + (R+2*d*Omax+4*d+4)
      ≤ d*n^7 := by
  let D := d*n^6
  have hn1 : 1 ≤ n := by omega
  have Hx : 2*S+6*B ≤ 50*n := by omega
  have Hr : R+F ≤ 16*n^2 := by omega
  have Hrx : (R+F)*(2*S+6*B) ≤ 800*n^3 :=
    (Nat.mul_le_mul Hr Hx).trans_eq (by ring)
  have H31 : n ≤ n^3 := Nat.le_self_pow (by decide) _
  have H4 : O*(16*n^3+6*B) ≤ 128*n^4 := by
    have hh : 16*n^3+6*B ≤ 64*n^3 := by omega
    exact (Nat.mul_le_mul (hO.trans hOm) hh).trans_eq (by ring)
  have hdN : 1 ≤ d*n^2 := Nat.mul_pos hd (Nat.pow_pos hn1)
  have hN : n ≤ d*n^2 := (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans
    (Nat.le_mul_of_pos_left _ hd)
  have hD : d ≤ d*n^2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hn1)
  have hhO : 2*d*Omax ≤ 4*(d*n^2) := by
    exact ((Nat.mul_le_mul_left _ hOm).trans_eq (by ring : (2*d)*(2*n) = 4*(d*n))).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left d (Nat.le_self_pow (by decide) _)))
  have hhR : R ≤ 8*(d*n^2) := hR.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hd))
  have H2 : R+2*d*Omax+4*d+4 ≤ 20*(d*n^2) := by omega
  have HrxD : 800*n^3 ≤ D := by
    calc
      _ ≤ n*n^3 := Nat.mul_le_mul_right _ (by omega)
      _ = n^4 := by ring
      _ ≤ n^6 := Nat.pow_le_pow_right hn1 (by decide)
      _ ≤ _ := Nat.le_mul_of_pos_left _ hd
  have H4D : 128*n^4 ≤ D := by
    calc
      _ ≤ n*n^4 := Nat.mul_le_mul_right _ (by omega)
      _ = n^5 := by ring
      _ ≤ n^6 := Nat.pow_le_pow_right hn1 (by decide)
      _ ≤ _ := Nat.le_mul_of_pos_left _ hd
  have H2D : 20*(d*n^2) ≤ D := by
    calc
      _ = d*(20*n^2) := by ring
      _ ≤ d*(n*n^2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
      _ = d*n^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (by decide))
  calc
    _ ≤ D+D+D+D := Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add le_rfl (Hrx.trans HrxD)) (H4.trans H4D)) (H2.trans H2D)
    _ = D*4 := by ring
    _ ≤ D*n := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by unfold D; ring

theorem visitRun_live_count {A K s d : ℕ} (hA : 90 ≤ A) (hK : 16 ≤ K) (hdy : K = 2^s)
    (hcut : A^2 ≤ K) (hd : 1 ≤ d) (variance : ℕ → ℝ)
    (gradient : Vec d → Vec d) (noise : Noise (s*A) d)
    (fuel depth : ℕ) (cfg : PackedConfig (s*A) d)
    (h : Live A K s d depth cfg.abstract) (hS : Sized cfg (blockSize (s*A)))
    (hdepth : fuel+depth+1 = K/2)
    (hvar : ∀ k < fuel, variance k = ForceTree.noiseVariance (outputWeight (s*A)) k) :
    (visitRun (q A K) (bits A K s) variance gradient noise fuel cfg).tape.length ≤
      d*n A K^7*(VisitCost.fan (2^(s*A)) (K/2))^fuel := by
  let p := s*A
  let M := (2^p:ℕ)
  let n₀ := n A K
  let q₀ := q A K
  let L : ℝ := bits A K s
  let H := K/2
  let B := blockSize p
  let f := VisitCost.fan M H
  let b := d*n₀^7
  have P := VisitCoefficients.fixed_parameters hA hK hdy hcut
  have hA' : 18 ≤ A := by omega
  have hA1 : 1 ≤ A := by omega
  have hp : 1 ≤ p := P.p_pos
  have hm0 : M₀ A K = M := M₀_dyadic hdy
  have hnEq : n₀ = M^4 := by dsimp [n₀,n]; rw [hm0]
  have hm16 : 16 ≤ M := (show 16 ≤ K from hK).trans
    ((Nat.le_self_pow (by omega : A ≠ 0) K).trans_eq hm0)
  have hn16 : 4096 ≤ n₀ := by
    rw [hnEq]
    exact (show 4096 ≤ 16^4 by decide).trans (Nat.pow_le_pow_left hm16 4)
  have hn1 : 1 ≤ n₀ := by omega
  have hm0' : 1 ≤ M := by omega
  have hb1 : 1 ≤ b := by unfold b; exact Nat.mul_pos hd (Nat.pow_pos hn1)
  have hkM : K ≤ n₀ := (Nat.le_self_pow (by omega : A ≠ 0) K).trans
    (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  have hm1 : M+1 ≤ 2*M := by omega
  have hm2 : M^2+1 ≤ 2*M^2 := by
    have xx : 0 < M^2 := Nat.pow_pos (by omega)
    omega
  have hBn : B ≤ 8*n₀ := by
    rw [hnEq]
    change (M^2+1)*(M+1)*(M+1) ≤ _
    exact (Nat.mul_le_mul (Nat.mul_le_mul hm2 hm1) hm1).trans_eq (by ring)
  have hOutCap : M^2+1 ≤ 2*n₀ := by
    rw [hnEq]
    exact hm2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm0' (by decide)))
  induction fuel generalizing depth cfg with
  | zero =>
    by_cases hh : cfg.task = .decode <;>
      simpa [visitRun, taskEqRun, Exec.thenDo, hh, Exec.pure, b] using hb1
  | succ k ih =>
    have hdp : depth+1 < K/2 := by omega
    have hFuel : k = K/2-(depth+2) := by omega
    have hvarK := hvar k (Nat.lt_succ_self _)
    have hvar' (i : ℕ) (hi : i < k) := hvar i (by omega)
    let cont := visitRun q₀ L variance gradient noise k
    let ctl := visit q₀ L gradient noise k
    let T := b*f^k
    let look := 2*cfg.scope.length+6*B
    have he (x : PackedConfig p d) : (cont x).value = ctl x.abstract :=
      visitRun_exact hp q₀ L variance gradient noise k x hvar'
    have hgSize : cfg.scope.length ≤ H := by
      have hlen := live_scope_bound h P hA'
      simp only [PackedConfig.abstract, PackedScope.abstract, List.length_map] at hlen
      exact hlen.trans hdp.le
    have hgSizeN : cfg.scope.length ≤ n₀ := hgSize.trans (by dsimp [H]; omega)
    have hg := (h.ready P hA').good
    have hrCap : cfg.row.refs.length ≤ 8*n₀^2 := by
      have hsize : cfg.abstract.scope.length ≤ n₀ := by
        simpa [PackedConfig.abstract, PackedScope.abstract] using hgSizeN
      exact (hg.1.2.trans (Nat.mul_le_mul hsize hBn)).trans_eq (by ring)
    have hARefs := activeRefs_bound cfg.abstract hg
    have hRef (a : Addr p × ℝ) (c : PackedConfig p d) (_ : a ∈ activeRefs cfg.row)
        (hcall : (packedReferRun cfg a.1).value = some c) : (cont c).tape.length ≤ T := by
      have hRefTok := packedReferRun_abstract cfg a.1
      rw [hcall, Option.map_some] at hRefTok
      have hc := h.reference a.1 hRefTok.symm hdp
      exact ih (depth+1) c hc (packedRefer_sized hS hcall) (by omega) hvar'
    let refs := (activeRefs cfg.row).map fun a => (callRef cont cfg a).value
    let G := readGain noise cfg.abstract
    let N := noise cfg.path .shift
    let pre := packedPrepareRun q₀ L (variance k) cfg refs N G
    let tab := gridBlock pre.value.2
    have hrefEq : refs = runningRefs q₀ L gradient noise k cfg.abstract := by
      unfold refs runningRefs
      simp only [callRef_abstract cont ctl he]
      rfl
    have hprepAbstract : (prepareRun q₀ L (variance k) cfg.abstract refs N G).tape.length ≤ d*n₀^6 := by
      have hh := actualPrepare_cost h hA hK hdy hcut hd hdp gradient noise
      unfold actualPrepare at hh
      rw [← hFuel] at hh
      rw [hrefEq, hvarK]
      exact hh
    have hPre : pre.tape.length ≤ d*n₀^6 + cfg.row.refs.length*look :=
      (packedPrepareRun_count q₀ L (variance k) cfg refs N G B hS).trans
        (Nat.add_le_add_right hprepAbstract _)
    have hOut (i : Clock p) : (cont (packedOutputRun cfg tab i).value).tape.length ≤ T := by
      let rr := (packedOutputRun cfg tab i).value
      let S := accumulate refs +
        (cfg.row.radius * √((VisitShift.endpoint (R q₀ (cfg.row.radius*cfg.row.speed)))^2 -
          variance k * shiftNorm cfg.abstract.scope cfg.row^2)) • N
      let table := gridRows q₀ L cfg.abstract S G
      have hw : tab = gridBlock ((allCube p).map table) := by
        unfold tab pre table S
        rw [packedPrepareRun_exact, prepareRun_exact]
        rfl
      have hr : rr.abstract = outputCfg cfg.abstract table i := by
        dsimp only [rr]
        rw [hw, packedOutputRun_abstract]
      exact ih (depth+1) rr (hr ▸ h.output S G i hdp)
        (packedOutput_sized hS (gridBlock_length_le _) i) (by omega) hvar'
    have hCount := chargedStep_count q₀ L (variance k) noise cont cfg hS hRef hPre hOut
    rw [visitRun]
    change (chargedStep q₀ L (variance k) noise cont cfg).tape.length ≤ b*f^(k+1)
    apply hCount.trans
    let u := (activeRefs cfg.row).length
    let o := numOutputs cfg
    have ho : o ≤ M^2+1 := numOutputs_le cfg
    have hu : u ≤ cfg.row.refs.length := by
      dsimp only [u, activeRefs]
      exact List.length_filter_le _ _
    have hbnd := arithmetic_budget hd hn16 hrCap hu hBn hgSizeN hOutCap ho
    have hsum : 1+u+o ≤ f := by
      have hh : u ≤ H*B := hARefs.trans (Nat.mul_le_mul_right _
        (by simpa [PackedConfig.abstract, PackedScope.abstract] using hgSize))
      have hf : f = 1+H*B+(M^2+1) := by unfold f B VisitCost.fan blockSize M p; ring
      rw [hf, add_assoc 1 u o, add_assoc 1 (H*B) (M^2+1)]
      exact Nat.add_le_add_left (Nat.add_le_add hh ho) _
    have hT : b ≤ T := by
      have hf : 0 < f := by unfold f VisitCost.fan; omega
      simpa [T] using Nat.mul_le_mul_left b (Nat.pow_pos (n:=k) hf)
    have hbnd' : d*n₀^6+(cfg.row.refs.length+u)*look+o*(16*n₀^3+6*B)+
        (cfg.row.refs.length+2*d*(M^2+1)+4*d+4) ≤ b := hbnd
    calc
      _ = (d*n₀^6+(cfg.row.refs.length+u)*look+o*(16*n₀^3+6*B)+
            (cfg.row.refs.length+2*d*(M^2+1)+4*d+4)) + (u+o)*T := by
        rw [hnEq]
        unfold u o look B p M
        ring
      _ ≤ b+(u+o)*T := Nat.add_le_add_right hbnd' _
      _ ≤ (1+u+o)*T := (Nat.add_le_add_right hT _).trans_eq (by ring)
      _ ≤ f*T := Nat.mul_le_mul_right _ hsum
      _ = _ := by unfold T; ring

end
end ColdStartV13.VisitChargeBounds
