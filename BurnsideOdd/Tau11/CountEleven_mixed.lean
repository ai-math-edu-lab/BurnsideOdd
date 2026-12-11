import BurnsideOdd.LemH12XG

namespace BurnsideOdd.CountEleven
open RankCtx Ind S71 S71b S71c S71d L510 GapMid RunCls Shifts12 LemH12X
variable {m n k : ℕ} (T : TowerFull m n 11 0 (k : ℕ∞))
local notation "C" => RankR.ctxR T
local notation "outW" X => RankR.canRw T (RankR.tieCR T) X

private theorem budgets (hn : 413 ≤ n) {X u a : Wd m} {E : ℕ ≃ ℕ}
    (scan : X ∈ S47.SCan C ((n:ℚ)-127)) (hE : PosCorr T X E) {l c r : ℕ}
    (oc : OccAt C 58 (outW X) c u) (ha : a ∈ (C).Root) (hf : FracPower a u)
    (lc : Adj T (outW X) l c) (cr : Adj T (outW X) c r) :
    let σ := reverseLabels T X E
    let left := if l ∈ σ then 23 else 0
    let right := if r ∈ σ then 23 else 0
    ((¬ ∃ x, CertM.LiveT T X x ∧ E x=c) →
      c ∉ σ ∧ (l ∈ σ ∨ r ∈ σ) ∧ u.length < (58+left+right)*a.length) ∧
    (c ∈ σ → 105*a.length < u.length + (left+right)*a.length) := by
  classical
  let σ := reverseLabels T X E
  let charge (j : ℕ) := if j ∈ σ then 23 else 0
  have ax := (RankR.hyps T (by omega) (by decide) (by omega)).1
  have HR : CertM.RunWordHyp C 58 (RankR.thr n 11) RankR.mSeq (RankR.tieCR T X) X :=
    TurnProp.runWordHypR_of_scan T (by decide) (show 36*11+16 ≤ n by omega) (RankR.tieCR T) scan
  have wins := fun x (hx : x ∈ turnedX T X) =>
    CertM.live_turned_tower T (by decide) (by omega) (RankR.tieCR T) scan hx (turnedX T X).length
  have nd := canCfgW_nodup ax HR.self (RankR.thr n 11) RankR.mSeq (RankR.tieCR T X)
  have corr : Corresponds T X E := by simpa only [List.take_length] using hE.1
  have al (j) : Allow T (outW X) (· ∈ σ) j a (charge j) := by
    by_cases h : j ∈ σ
    · exact allow_big T (by simp [charge,h])
    · exact allow_not T h
  have hl p (adj : Adj T (outW X) p c) : Allow T (outW X) (· ∈ σ) p a (charge l) := by
    rw [adj.left_unique T lc]; exact al l
  have hr p (adj : Adj T (outW X) c p) : Allow T (outW X) (· ∈ σ) p a (charge r) := by
    rw [adj.right_unique T cr]; exact al r
  constructor
  · intro missing
    have off : c ∉ σ := by
      intro mem
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
      exact missing ⟨x,wins x hx,eq⟩
    have low : ¬ Persistent C 58 (outW X) σ c := fun high =>
      missing (live_of_persistent T (by decide) hn scan hE high)
    have fail : ∃ γ : List ℕ, γ.Nodup ∧ (∀ j ∈ γ, j ∈ σ) ∧ NewStart T (outW X) γ c := by
      by_contra none
      apply low
      refine ⟨oc.mem_labels ax HR.canR,?_⟩
      intro γ nd sub z b side
      by_contra! small
      exact none ⟨γ,nd,sub,fun mem => off (sub _ mem),z,b,side,small⟩
    obtain ⟨γ,ng,sub,new⟩ := fail
    obtain ⟨_,⟨j,mem,adj⟩,size⟩ := new_bound T ax HR.canR ng oc new ha hf
    refine ⟨off,?_,size (charge l) (charge r)
      (fun j h hj => hl j h (sub j hj)) (fun j h hj => hr j h (sub j hj))⟩
    rcases adj with a | a
    · exact Or.inl (a.left_unique T lc ▸ sub j mem)
    · exact Or.inr (a.right_unique T cr ▸ sub j mem)
  · intro on
    exact turned_bound T ax HR.canR corr scan nd wins oc on ha hf hl hr

theorem mixed_packing (live turned : ℕ → Prop) [DecidablePred live] [DecidablePred turned]
    (len root : ℕ → ℕ) (perL : ∀ i j, i%2=j%2 → len i=len j)
    (perR : ∀ i j, i%2=j%2 → root i=root j) {s t : ℕ} (lo : 2 ≤ s) (hi : t+2 < 20)
    (nonempty : s ≤ t) (inc : ∀ i, turned i → live i)
    (miss : ∀ i, ∃ d ∈ Finset.Icc s t, d%2=i%2 ∧ ¬live d)
    (loss : ∀ i, 0 < i → i+1 < 20 → ¬live i →
      (turned (i-1) ∨ turned (i+1)) ∧
      len i < (58+(if turned (i-1) then 23 else 0)+(if turned (i+1) then 23 else 0))*root i)
    (gain : ∀ i, 0 < i → i+1 < 20 → turned i →
      105*root i < len i + ((if turned (i-1) then 23 else 0)+(if turned (i+1) then 23 else 0))*root i) :
    t+1-s ≤ ((Finset.Icc s t).filter live).card + (t+3-s)/3 := by
  have limits (i : ℕ) : 82*root i < len i ∧ len i < 104*root i := by
    constructor
    · obtain ⟨j,jm,jp,no⟩ := miss (i+1)
      obtain ⟨sj,jt⟩ := Finset.mem_Icc.mp jm
      have neg : ¬ turned j := fun h => no (inc j h)
      rcases (loss j (by omega) (by omega) no).1 with lhs | rhs
      · have g := gain (j-1) (by omega) (by omega) lhs
        simp only [show j-1+1=j by omega,neg,↓reduceIte] at g
        rw [← perR (j-1) i (by omega),← perL (j-1) i (by omega)]
        split at g <;> omega
      · have g := gain (j+1) (by omega) (by omega) rhs
        simp only [Nat.add_sub_cancel,neg,↓reduceIte] at g
        rw [← perR (j+1) i (by omega),← perL (j+1) i (by omega)]
        split at g <;> omega
    · obtain ⟨j,jm,jp,no⟩ := miss i
      obtain ⟨sj,jt⟩ := Finset.mem_Icc.mp jm
      have f := (loss j (by omega) (by omega) no).2
      rw [← perR j i jp,← perL j i jp]
      split at f <;> split at f <;> omega
  have spaced (j) (jm : j ∈ Finset.Icc s t) (no : ¬live j) : live (j+1) ∧ live (j+2) := by
    obtain ⟨sj,jt⟩ := Finset.mem_Icc.mp jm
    have neg : ¬turned j := fun h => no (inc j h)
    have f := (loss j (by omega) (by omega) no).2
    have b := (limits j).1
    have on : turned (j+1) := by
      by_contra n
      simp only [n,↓reduceIte] at f
      split at f <;> omega
    have g := gain (j+1) (by omega) (by omega) on
    simp only [Nat.add_sub_cancel,neg,↓reduceIte] at g
    have b' := (limits (j+1)).2
    refine ⟨inc _ on,inc _ (by
      by_contra n
      simp only [n,↓reduceIte] at g
      omega)⟩
  let I := Finset.Icc s t
  let J := I.filter (fun j => ¬live j)
  have quota : J.card ≤ (Finset.range ((t+3-s)/3)).card := by
    apply Finset.card_le_card_of_injOn (fun j => (j-s)/3)
    · intro j jm
      obtain ⟨js,jt⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp jm).1
      apply Finset.mem_range.mpr
      change (j-s)/3 < (t+3-s)/3
      omega
    · intro x xm y ym eq
      obtain ⟨xi,nx⟩ := Finset.mem_filter.mp xm
      obtain ⟨yi,ny⟩ := Finset.mem_filter.mp ym
      obtain ⟨sx,xt⟩ := Finset.mem_Icc.mp xi
      obtain ⟨sy,yt⟩ := Finset.mem_Icc.mp yi
      have lt (a b) (ma : a ∈ I) (mb : b ∈ I) (na : ¬ live a) (nb : ¬live b) (ab : a<b) :
          a+3 ≤ b := by
        have sp := spaced a ma na
        by_contra! small
        rcases (show b=a+1 ∨ b=a+2 by omega) with rfl | rfl
        · exact nb sp.1
        · exact nb sp.2
      have := lt x y xi yi nx ny
      have := lt y x yi xi ny nx
      change (x-s)/3=(y-s)/3 at eq
      omega
  rw [Finset.card_range] at quota
  have tally := Finset.card_filter_add_card_filter_not (s := I) live
  change (I.filter live).card+J.card=I.card at tally
  have e : I.card = t+1-s := Nat.card_Icc _ _
  change t+1-s ≤ (I.filter live).card + (t+3-s)/3
  omega

def parityPick {α : Type*} (a b : α) (i : ℕ) : α := if i%2=0 then a else b

theorem bridge_inconsistent (hn : 413 ≤ n) {X u w a b : Wd m} {E : ℕ ≃ ℕ}
    (scan : X ∈ S47.SCan C ((n:ℚ)-127)) (hE : PosCorr T X E)
    (c : ℕ → ℕ) (occ : ∀ i, i < 20 → OccAt C 58 (outW X) (c i) (parityPick u w i))
    (ha : a ∈ (C).Root) (hb : b ∈ (C).Root) (fa : FracPower a u) (fb : FracPower b w)
    (adj : ∀ i, i+1 < 20 → Adj T (outW X) (c i) (c (i+1)))
    {J K D : ℕ} (start : 1 ≤ J) (stop : J+K ≤ 9) (cases : (4 ≤ K ∧ D=4) ∨ (6 ≤ K ∧ D=6))
    (total : ∀ S : Finset ℕ, (∀ i ∈ S, 2*J ≤ i ∧ i < 2*(J+K) ∧ ∃ x, CertM.LiveT T X x ∧ E x=c i) →
      S.card ≤ D)
    (one : ∀ (S : Finset ℕ) (j : ℕ), (∀ i ∈ S, 2*J ≤ i ∧ i < 2*(J+K) ∧ i%2=j%2 ∧
      ∃ x, CertM.LiveT T X x ∧ E x=c i) → S.card < D) : False := by
  classical
  let live (i : ℕ) := ∃ x, CertM.LiveT T X x ∧ E x=c i
  let turned (i : ℕ) := c i ∈ reverseLabels T X E
  let I := Finset.Icc (2*J) (2*(J+K)-1)
  have pos : 0 < K := by rcases cases with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
  have miss (i : ℕ) : ∃ d ∈ I, d%2=i%2 ∧ ¬ live d := by
    by_contra! ev
    let f (t : ℕ) := 2*(J+t)+i%2
    have inj : Function.Injective f := by intro x y h; dsimp [f] at h; omega
    have size := one ((Finset.range K).image f) i (by
      intro d mem
      obtain ⟨t,th,rfl⟩ := Finset.mem_image.mp mem
      have ht := Finset.mem_range.mp th
      have m : f t ∈ I := Finset.mem_Icc.mpr (by dsimp [f]; constructor <;> omega)
      have par : f t%2=i%2 := by dsimp [f]; omega
      exact ⟨(Finset.mem_Icc.mp m).1,by have := (Finset.mem_Icc.mp m).2; omega,par,ev _ m par⟩)
    rw [Finset.card_image_of_injective _ inj,Finset.card_range] at size
    rcases cases with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
  have win (i : ℕ) (it : turned i) : live i := by
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp it
    exact ⟨x,CertM.live_turned_tower T (by decide) (by omega) (RankR.tieCR T) scan hx _,eq⟩
  have root i : parityPick a b i ∈ (C).Root := by simp only [parityPick]; split <;> assumption
  have frac i : FracPower (parityPick a b i) (parityPick u w i) := by
    by_cases h : i%2=0 <;> simp [parityPick,h,fa,fb]
  have bd i (l : 0 < i) (r : i+1 < 20) := budgets T hn scan hE (occ i (by omega)) (root i)
    (frac i) (show Adj T (outW X) (c (i-1)) (c i) by
      simpa only [show i-1+1=i by omega] using adj (i-1) (by omega)) (adj i r)
  have pack := mixed_packing live turned (fun i => (parityPick u w i).length)
    (fun i => (parityPick a b i).length)
    (fun i j e => by simp only [parityPick,e]) (fun i j e => by simp only [parityPick,e])
    (s := 2*J) (t := 2*(J+K)-1) (by omega) (by omega) (by omega) win miss
    (fun i l r missing => ((bd i l r).1 missing).2) (fun i l r => (bd i l r).2)
  have maxLive := total (I.filter live) (by
    intro i hi
    obtain ⟨h,li⟩ := Finset.mem_filter.mp hi
    obtain ⟨lo,up⟩ := Finset.mem_Icc.mp h
    exact ⟨lo,by omega,li⟩)
  change _ ≤ (I.filter live).card+_ at pack
  rcases cases with ⟨_,_⟩ | ⟨_,_⟩ <;> omega

end BurnsideOdd.CountEleven
