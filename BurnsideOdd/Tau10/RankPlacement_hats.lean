import BurnsideOdd.Tau10.RankPlacement_chains
import BurnsideOdd.Sp12VHat
import BurnsideOdd.Sp12RSides
import BurnsideOdd.Sp12YMarkedVertex

namespace BurnsideOdd.RankPlacement

section

open Sp12R Low RankR Ind RankCtx S71 S71b S71c Rank2 Sp12X Sp12Y

variable {m n : ℕ}

section Hat

variable (T : TowerFull m n 10 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

include hT hcan1 in
theorem signedJoin_eqTen (odd : n%2=1) (hn : 377≤n)
    {c d : Fin m × Bool} {j g : ℕ} (hj : 2*j<n) (hg : 2*g<n)
    (reduced : 0<j → 0<g → c ≠ li d) :
    can1 n (List.replicate j c ++ List.replicate g d) = signedJoin n c j d g := by
  classical
  by_cases eq : c=d
  · subst d
    rw [signedJoin,if_pos rfl,← List.replicate_add]
    split
    next lt => exact Rank2.can1_nf odd (nf_rep _ lt)
    next large =>
      apply Rank2.can1_eq_of T hT hcan1 odd (by omega) (nf_rep _ (by omega))
      have h := flip_mem (N:=Rank2.N1 T) (Rank2.n1_letter T hT) [] [] c
        (a:=j+g) (b:=n-(j+g)) (by omega)
      simp only [List.nil_append,List.append_nil] at h
      exact pi_eq_iff.mpr h
  · rw [signedJoin,if_neg eq]
    apply Rank2.can1_nf odd
    by_cases l : j=0
    · simpa [l] using nf_rep d hg
    by_cases r : g=0
    · simpa [r] using nf_rep c hj
    apply Rank2.nf_two_runs_ne hj hg
    have noninv := reduced (by omega) (by omega)
    rintro gen
    obtain ⟨a,p⟩ := c
    obtain ⟨b,q⟩ := d
    change a=b at gen
    subst b
    cases p <;> cases q <;> simp_all [li]

end Hat

end

section

open Sp12Y Low RankR Sp12X

variable {m n : ℕ}

theorem signedJoin_eq10 (s : Final5.Stage3 m n 10 1) (odd : n%2=1) (hn : 377≤n)
    {c d : Fin m × Bool} {j g : ℕ} (hj : 2*j<n) (hg : 2*g<n)
    (reduced : 0<j → 0<g → c ≠ li d) :
    can1 n (List.replicate j c ++ List.replicate g d) = signedJoin n c j d g :=
  signedJoin_eqTen s.val s.property.1 (s.property.2.2 rfl) odd hn hj hg reduced

theorem line_run_lengths10 (s : Final5.Stage3 m n 10 1) (hn : 377≤n)
    {c F : Wd m} {a : Fin m × Bool} {j : ℕ} (hc : c∈(ctxR s.val).Root)
    (frac : FracPower c F) (sub : List.replicate j a <:+: F) :
    j≤9 ∧ j<c.length := by
  have fr := S47.frac_sub frac sub
  constructor
  · by_contra! large
    have e : j=10+(j-10) := by omega
    have hit : List.replicate 10 a <:+: List.replicate j a := by
      conv_rhs => rw [e,List.replicate_add]
      exact (List.prefix_append _ _).isInfix
    exact Rank2.root_no_letter s.val (by omega) hc frac a (hit.trans sub)
  · have hr : P719a.Lr (List.replicate j a) := by
      intro x hx y hy
      exact (eq_of_mem_rep hx).trans (eq_of_mem_rep hy).symm
    have small := run_one_short10 s.val hn hr c hc _ (List.infix_refl _) fr
    simpa using small

end

section

open Sp12Y RankCtx RankR Low

variable {m n : ℕ}

theorem signed_turn10 (s : Final5.Stage3 m n 10 1) (odd : n%2=1) (hn : 377≤n)
    {a L u S v : Wd m} (ha : a∈(ctxR s.val).Root) (normal : NF n (L++u++S))
    (maximal : (ctxR s.val).MaxOcc L u S) (cv : (ctxR s.val).IsCompl a u v)
    (fits : u.length<n*a.length) (room : 10≤v.length) :
    ∃ (L₀ V S₀ : Wd m) (c c₁ d₁ d : Fin m × Bool) (e f h g : ℕ),
      L=L₀++List.replicate e c ∧ v=List.replicate f c₁++V++List.replicate h d₁ ∧
      S=List.replicate g d++S₀ ∧ 0<f ∧ 0<h ∧ f≤9 ∧ h≤9 ∧ f<a.length ∧ h<a.length ∧
      (ctxR s.val).can (L++v++S)=L₀++signedJoin n c e c₁ f++V++signedJoin n d₁ h d g++S₀ ∧
      ∀ P Q : Wd m, NF n (P++List.replicate e c) →
        (P=[] ∨ (1≤e ∧ ∀ z∈P.getLast?, z.1≠c.1)) →
        NF n (List.replicate g d++Q) → (Q=[] ∨ (1≤g ∧ ∀ z∈Q.head?, z.1≠d.1)) →
        (ctxR s.val).can (P++List.replicate e c++v++(List.replicate g d++Q))=
          P++signedJoin n c e c₁ f++V++signedJoin n d₁ h d g++Q := by
  let T := s.val
  obtain ⟨L₀,V,S₀,c,c₁,d₁,d,e,f,h,g,hL,hvform,hS,hP₀,hS₀,_,_,hf,hh,hf',hh',he',hg',_,_,replace⟩ :=
    Rank2.turn_shape T s.property.1 (s.property.2.2 rfl) odd (by omega) (by decide) (by omega)
      ha normal maximal cv fits room
  have hvh : v.head? = some c₁ := by
    rw [hvform]
    obtain ⟨f₀,rfl⟩ : ∃ f₀, f=f₀+1 := ⟨f-1,by omega⟩
    simp [List.replicate_succ]
  have hvl : v.getLast? = some d₁ := by
    rw [hvform]
    obtain ⟨h₀,rfl⟩ : ∃ h₀, h=h₀+1 := ⟨h-1,by omega⟩
    rw [List.replicate_succ',← List.append_assoc,List.getLast?_append]
    simp
  have cr : 0<e → 0<f → c≠li c₁ := by
    intro he _ eq
    have lc : L.getLast?=some c := by
      obtain ⟨e₀,rfl⟩ : ∃ e₀, e=e₀+1 := ⟨e-1,by omega⟩
      rw [hL,List.replicate_succ',← List.append_assoc,List.getLast?_append]
      simp
    apply Rank2.compl_first T ha maximal cv fits c lc c₁ hvh
    rw [eq,li_li]
  have dr : 0<h → 0<g → d₁≠li d := by
    intro _ hg
    have sh : S.head?=some d := by
      obtain ⟨g₀,rfl⟩ : ∃ g₀, g=g₀+1 := ⟨g-1,by omega⟩
      rw [hS]
      simp [List.replicate_succ]
    exact Rank2.compl_last T ha maximal cv fits d₁ hvl d sh
  have left := signedJoin_eq10 s odd hn he' (by omega : 2*f<n) cr
  have right := signedJoin_eq10 s odd hn (by omega : 2*h<n) hg' dr
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have hb := ax.root_inv a ha
  rw [ctxR_winv] at hb
  have fp : FracPower (FreeGroup.invRev a) v := by
    have r := cv.append_winv
    rw [ctxR_winv,ctxR_n,ctxR_winv] at r
    exact ⟨n,(show v <+: (List.replicate n (FreeGroup.invRev a)).flatten from ⟨_,r⟩).isInfix⟩
  have lf := (line_run_lengths10 s hn hb fp (show List.replicate f c₁ <:+: v by
    rw [hvform,List.append_assoc];exact List.infix_append_left)).2
  have rf := (line_run_lengths10 s hn hb fp (show List.replicate h d₁ <:+: v by
    rw [hvform];exact List.infix_append_right)).2
  rw [FreeGroup.invRev_length] at lf rf
  have app := replace L₀ S₀ (by rw [← hL];exact normal.infix (by rw [List.append_assoc];exact List.infix_append_left)) hP₀
    (by rw [← hS];exact normal.infix List.infix_append_right) hS₀
  rw [← hL,← hS,left,right] at app
  refine ⟨L₀,V,S₀,c,c₁,d₁,d,e,f,h,g,hL,hvform,hS,hf,hh,by omega,by omega,lf,rf,app,?_⟩
  intro P Q hp hp' hq hq'
  simpa only [left,right] using replace P Q hp hp' hq hq'

end

section

open Sp12Y RankCtx RankR Low

variable {m n : ℕ}

theorem type2_vertex10 (s : Final5.Stage3 m n 10 1) (odd : n%2=1) (hn : 377≤n)
    {P S v L D₁ D₂ D₃ F E₁ E₂ E₃ R : Wd m}
    (turn : (ctxR s.val).Type2 P S v L D₁ D₂ D₃ F E₁ E₂ E₃ R) {j : ℕ}
    (lo : D₂.length≤j) (hi : j≤D₂.length+F.length) :
    can1 n (P++v.take j)=L++D₃++F.take (j-D₂.length) := by
  let C := ctxR s.val
  have ax := (hyps s.val (by omega) (by decide) (by omega)).1
  have vre : v.take j=D₂++F.take (j-D₂.length) := by
    rw [turn.hv,List.append_assoc,List.take_append,List.take_of_length_le lo,
      List.take_append_of_le_length (by omega)]
  have nd := (Rank2.mem_Can_ctxR1 s.val (s.property.2.2 rfl) odd (by omega)).1 (ax.can_mem (P++v++S))
  have sub : L++D₃++F.take (j-D₂.length) <+: C.can (P++v++S) := by
    refine ⟨F.drop (j-D₂.length)++E₃++R,?_⟩
    rw [turn.hres]
    simp only [List.append_assoc,←List.append_assoc (F.take _) (F.drop _),List.take_append_drop]
  apply Rank2.can1_eq_of s.val s.property.1 (s.property.2.2 rfl) odd (by omega) (nd.infix sub.isInfix)
  apply Rank2.cls_to_cl
  have eq := ax.tri_cls _ _ _ turn.triD
  rw [vre,turn.hL]
  simp only [ax.cls_append,←eq,mul_assoc]

end

section

open Sp12V Low RankR Ind RankCtx S71 S71b S71c Rank2 Sp12X Sp12Y Sp12R

variable {m n : ℕ}

section Hat

variable (T : TowerFull m n 10 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

include hT hcan1 in
set_option maxHeartbeats 4000000 in
theorem hat_local_right_syll210 (odd : n % 2 = 1) (hn : 377 ≤ n)
    {Z₁ Z₂ u L b : Wd m} {x y y' : Fin m × Bool} {g : ℕ} (hg : 1 ≤ g) (hxy : y.1 ≠ x.1)
    (hxy' : y'.1 ≠ x.1)
    (hA : L ++ u ++ (List.replicate g x ++ y :: Z₁) ∈ (ctxR T).Can)
    (hA₂ : L ++ u ++ (List.replicate g x ++ y' :: Z₂) ∈ (ctxR T).Can)
    (hmax : (ctxR T).MaxOcc L u (List.replicate g x ++ y :: Z₁))
    (hb : b ∈ (ctxR T).Root) (hfb : FracPower b u) (h1 : ((ctxR T).τ + 1) * b.length ≤ u.length)
    (h2 : u.length + (2 * (ctxR T).S + (ctxR T).τ + 1) * b.length ≤ (ctxR T).n * b.length)
    {P₁ w₁ S₁ P₂ w₂ S₂ : Wd m}
    (H₁ : (ctxR T).HatOcc L u (List.replicate g x ++ y :: Z₁) P₁ w₁ S₁)
    (H₂ : (ctxR T).HatOcc L u (List.replicate g x ++ y' :: Z₂) P₂ w₂ S₂) :
    w₂ = w₁ := by
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have hn3 : 3 ≤ n := by omega
  have hCτ : (ctxR T).τ = 10 := ctxR_τ T
  have hCS : (ctxR T).S = 10 := ctxR_S T
  have hCn : (ctxR T).n = n := ctxR_n T
  rw [hCτ, hCS, hCn] at h2
  rw [hCτ] at h1
  obtain ⟨a, v, L', D₁, D₂, D₃, v', E₁, E₂, E₃, R', x₁, y₁, ha, hv, Tt, hLh, hRh, hweq, hMw⟩ :=
    H₁
  obtain ⟨aq, vq, Lq, G₁, G₂, G₃, vq', K₁, K₂, K₃, Rq', xq, yq, haq, hvq, Tq, hLq, hRq, hwqeq,
    hMq⟩ := H₂
  have hbl := (hC.root_primitive b hb).length_pos
  have hal : a.length = b.length := hC.root_length_eq hb ha hfb (IsCompl.fracPower hv)
    (by rw [hCτ]; exact h1)
  have haql : aq.length = b.length := hC.root_length_eq hb haq hfb (IsCompl.fracPower hvq)
    (by rw [hCτ]; exact h1)
  have haq_eq : aq = a := by
    obtain ⟨w₀, hw₀, -⟩ := hv
    obtain ⟨wq₀, hwq₀, -⟩ := hvq
    exact prefix_root_eq (p := u) (r := w₀) (r' := wq₀) hw₀ hwq₀ (by rw [haql, hal])
      (by rw [hal]; nlinarith)
  rw [haq_eq] at hvq
  have hvv : vq = v := by
    obtain ⟨w₀, hw₀, hv₀⟩ := hv
    obtain ⟨wq₀, hwq₀, hvq₀⟩ := hvq
    have e' : wq₀ = w₀ := List.append_cancel_left (hwq₀.trans hw₀.symm)
    rw [hvq₀, hv₀, e']
  rw [hvv] at Tq
  have hlen := hv.length
  have hcost := hC.cost_remainder ha hv Tt
  obtain ⟨hcsD, hcsE, hcsL⟩ := hC.cost_sides ha hv Tt
  have hcostq := hC.cost_remainder ha hv Tq
  obtain ⟨hcsDq, hcsEq, hcsLq⟩ := hC.cost_sides ha hv Tq
  rw [hal, hCS] at hcost hcostq hcsD hcsE hcsDq hcsEq
  rw [hal, hCn] at hlen
  have hv'len : ((ctxR T).τ + 1) * a.length ≤ v'.length := by
    rw [hal, hCτ]
    nlinarith
  have hc₀ := hC.root_inv a ha
  have hc₀l : (winv (ctxR T).inv a).length = a.length := winv_length _ _
  have hc₀pos : 0 < (winv (ctxR T).inv a).length := by
    rw [hc₀l, hal]
    exact hbl
  have hvb : v <+: (List.replicate (ctxR T).n (winv (ctxR T).inv a)).flatten := ⟨_, hv.append_winv⟩
  have iD₂ : D₂ <:+: v := ⟨[], v' ++ E₁, by simp [Tt.hv]⟩
  have hD₂ : D₂.length < (ctxR T).S * (winv (ctxR T).inv a).length :=
    hC.runs Tt.side_D₂ hc₀ ⟨(ctxR T).n, iD₂.trans hvb.isInfix⟩ ⟨[], [], by simp⟩
  obtain ⟨δ, ρ, hkhs, hδ⟩ := pow_split (m₁ := (ctxR T).S) (m₂ := (ctxR T).τ + 1) hc₀pos
    (show D₂ ++ v' ++ (E₁ ++ winv (ctxR T).inv u) = (List.replicate (ctxR T).n (winv (ctxR T).inv a)).flatten by
      rw [← hv.append_winv, Tt.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hD₂) (by rw [hc₀l, hal, hCS, hCτ]; nlinarith)
  have iG₂ : G₂ <:+: v := ⟨[], vq' ++ K₁, by simp [Tq.hv]⟩
  have hG₂ : G₂.length < (ctxR T).S * (winv (ctxR T).inv a).length :=
    hC.runs Tq.side_D₂ hc₀ ⟨(ctxR T).n, iG₂.trans hvb.isInfix⟩ ⟨[], [], by simp⟩
  obtain ⟨δq, ρq, hvqs, hδq⟩ := pow_split (m₁ := (ctxR T).S) (m₂ := (ctxR T).τ + 1) hc₀pos
    (show G₂ ++ vq' ++ (K₁ ++ winv (ctxR T).inv u) = (List.replicate (ctxR T).n (winv (ctxR T).inv a)).flatten by
      rw [← hv.append_winv, Tq.hv]
      simp [List.append_assoc])
    (Nat.le_of_lt hG₂) (by rw [hc₀l, hal, hCS, hCτ]; nlinarith)
  rw [hCS] at hD₂
  rw [hc₀l, hal] at hD₂

  have nA : NF n (L ++ u ++ (List.replicate g x ++ y :: Z₁)) :=
    (mem_Can_ctxR1 T hcan1 odd hn3).mp hA
  have nA₂ : NF n (L ++ u ++ (List.replicate g x ++ y' :: Z₂)) :=
    (mem_Can_ctxR1 T hcan1 odd hn3).mp hA₂
  have hun : u.length < n * a.length := by rw [hal]; nlinarith
  have hvl : 10 ≤ v.length := by nlinarith
  obtain ⟨L₀, V, S₀, c, c₁, d₁, d, eL, f, h, g', hL, hvf, hS, hP₀, hS₀, hLe, hSg, hf, hh, hf', hh',
    he', hg', hlenW, -, hres⟩ := turn_shape T hT hcan1 odd hn3 (by omega) (by omega) ha nA hmax hv hun hvl

  have hSx : ∀ i, i < g → (List.replicate g x ++ y :: Z₁)[i]? = some x := by
    intro i hi
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
    simp [hi]
  have hSd : ∀ i, i < g' → (List.replicate g x ++ y :: Z₁)[i]? = some d := by
    intro i hi
    rw [hS, List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
    simp [hi]
  have hg1 : 1 ≤ g' := hSg (by simp)
  have hdx : d = x := by
    have := (hSd 0 (by omega)).symm.trans (hSx 0 (by omega))
    simpa using this
  subst hdx
  have hgg : g' = g := by
    rcases Nat.lt_trichotomy g' g with hlt | heq | hgt
    · exfalso
      rcases hS₀ with h0 | ⟨-, hh0⟩
      · have := congrArg List.length hS
        simp [h0] at this
        omega
      · have hS0x : S₀[0]? = some d := by
          have e1 := hSx g' hlt
          rw [hS] at e1
          have e2 := get_right (List.replicate g' d) S₀ 0
          simp only [List.length_replicate, Nat.add_zero] at e2
          rw [← e2]
          exact e1
        apply hh0 d (by rw [List.head?_eq_getElem?]; exact hS0x)
        rfl
    · exact heq
    · exfalso
      have e1 := hSd g hgt
      have e2 := get_right (List.replicate g d) (y :: Z₁) 0
      simp only [List.length_replicate, Nat.add_zero] at e2
      rw [e2] at e1
      simp at e1
      exact hxy (by rw [e1])
  subst hgg
  have hS₀e : S₀ = y :: Z₁ := (List.append_cancel_left hS).symm
  have cond : ∀ Z : Wd m, (y :: Z = [] ∨ (1 ≤ g' ∧ ∀ z ∈ (y :: Z).head?, z.1 ≠ d.1)) := by
    intro Z
    right
    refine ⟨hg, fun z hz => ?_⟩
    simp at hz
    subst hz
    exact hxy
  have cond' : ∀ Z : Wd m, (y' :: Z = [] ∨ (1 ≤ g' ∧ ∀ z ∈ (y' :: Z).head?, z.1 ≠ d.1)) := by
    intro Z
    right
    refine ⟨hg, fun z hz => ?_⟩
    simp at hz
    subst hz
    exact hxy'
  have nL0 : NF n (L₀ ++ List.replicate eL c) := by
    rw [← hL]
    exact nA.infix (by rw [List.append_assoc]; exact List.infix_append_left)
  have nS₁ : NF n (List.replicate g' d ++ y :: Z₁) := nA.infix List.infix_append_right
  have nS₂ : NF n (List.replicate g' d ++ y' :: Z₂) := nA₂.infix List.infix_append_right
  obtain ⟨E3, hE3⟩ : ∃ E3, E3 = can1 n (List.replicate h d₁ ++ List.replicate g' d) := ⟨_, rfl⟩
  obtain ⟨cL, hcl⟩ : ∃ cL, cL = can1 n (List.replicate eL c ++ List.replicate f c₁) := ⟨_, rfl⟩
  obtain ⟨Pref, hPref⟩ : ∃ Pref, Pref = L₀ ++ cL ++ V ++ E3 := ⟨_, rfl⟩
  have hres₁ : (ctxR T).can (L ++ v ++ (List.replicate g' d ++ y :: Z₁)) = Pref ++ y :: Z₁ := by
    have := hres L₀ (y :: Z₁) nL0 hP₀ nS₁ (cond Z₁)
    rw [← hL] at this
    rw [this, hPref, hE3, hcl]
  have hres₂ : (ctxR T).can (L ++ v ++ (List.replicate g' d ++ y' :: Z₂)) = Pref ++ y' :: Z₂ := by
    have := hres L₀ (y' :: Z₂) nL0 hP₀ nS₂ (cond' Z₂)
    rw [← hL] at this
    rw [this, hPref, hE3, hcl]

  have hword₁ : (ctxR T).can (L ++ v ++ (List.replicate g' d ++ y :: Z₁)) =
      (L' ++ D₃) ++ v' ++ (E₃ ++ R') := by
    rw [Tt.hres]; simp [List.append_assoc]
  have nres : NF n ((ctxR T).can (L ++ v ++ (List.replicate g' d ++ y :: Z₁))) :=
    (mem_Can_ctxR1 T hcan1 odd hn3).mp (hC.can_mem _)
  have nLD : NF n (L' ++ D₃) := nres.infix (by
    rw [hword₁, List.append_assoc]; exact List.infix_append_left)
  have hclLD : cl T (L' ++ D₃) = cl T (L ++ D₂) := by
    apply cls_to_cl T
    have ht := hC.tri_cls _ _ _ Tt.triD
    rw [hC.cls_append, hC.cls_append, ← ht, Tt.hL, hC.cls_append]
    simp only [mul_assoc]
  have hLDeq : can1 n (L ++ D₂) = L' ++ D₃ :=
    can1_eq_of T hT hcan1 odd hn3 nLD hclLD.symm
  have hLDlen : (L' ++ D₃).length ≤ L.length + D₂.length := by
    rw [← hLDeq]
    have := can1_length_le n (L ++ D₂)
    simp only [List.length_append] at this ⊢
    exact this
  have hvlen : v.length = f + V.length + h := by
    rw [hvf]; simp only [List.length_append, List.length_replicate]
  have hLlen : L.length = L₀.length + eL := by
    rw [hL]; simp only [List.length_append, List.length_replicate]
  have hb2 : 2 ≤ b.length := by
    rw [← hal]
    exact (root2_data T (by omega) ha).2
  have hres₁' : (P₁ ++ w₁) ++ S₁ = Pref ++ y :: Z₁ := by
    rw [← hres₁, hword₁, hLh, hRh, hweq]
    simp [List.append_assoc]
  have hP₁ : P₁.length ≤ (L' ++ D₃).length := by
    rw [hLh, List.length_append]; omega
  obtain ⟨cw, hcw, hcwf⟩ := hMw.1

  have hend : P₁.length + w₁.length < Pref.length := by
    by_contra hcon
    push_neg at hcon

    have hv'v : v' <:+: v := ⟨D₂, E₁, Tt.hv.symm⟩
    have hfv' : FracPower (winv (ctxR T).inv a) v' := ⟨(ctxR T).n, hv'v.trans hvb.isInfix⟩
    have hcv' : FracPower cw v' := S47.frac_sub hcwf ⟨x₁, y₁, by rw [hweq]⟩
    have hlenc : cw.length = (winv (ctxR T).inv a).length :=
      hC.root_length_eq hc₀ hcw hfv' hcv' (by rw [hc₀l]; exact hv'len)
    obtain ⟨r, hr⟩ := hcwf.letters

    have hRESw : ∀ i, i < w₁.length → (Pref ++ y :: Z₁)[P₁.length + i]? = w₁[i]? := by
      intro i hi
      rw [← hres₁', List.append_assoc, get_right, List.getElem?_append_left hi]
    have hRES : Pref ++ y :: Z₁ = (L₀ ++ cL) ++ V ++ (E3 ++ y :: Z₁) := by
      rw [hPref]; simp [List.append_assoc]
    have hRV : ∀ t, t < V.length → (Pref ++ y :: Z₁)[(L₀ ++ cL).length + t]? = V[t]? := by
      intro t ht
      rw [hRES, List.append_assoc, get_right, List.getElem?_append_left ht]
    have hRE : ∀ j, j < E3.length →
        (Pref ++ y :: Z₁)[(L₀ ++ cL).length + V.length + j]? = E3[j]? := by
      intro j hj
      rw [hRES]
      have := get_right ((L₀ ++ cL) ++ V) (E3 ++ y :: Z₁) j
      simp only [List.length_append] at this
      rw [show (L₀ ++ cL).length = L₀.length + cL.length by simp, this,
        List.getElem?_append_left hj]

    have hline := hv.append_winv
    have hLl : (v ++ winv (ctxR T).inv u).length = n * a.length := by
      simp only [List.length_append, winv_length]; rw [hal]; omega
    have hLP : ∀ i, i < n * a.length →
        (v ++ winv (ctxR T).inv u)[i]? = pw (winv (ctxR T).inv a) i := by
      intro i hi
      rw [hline]
      apply flat_letter
      rw [← hline]; omega
    have hLV : ∀ t, t < V.length → (v ++ winv (ctxR T).inv u)[f + t]? = V[t]? := by
      intro t ht
      rw [hvf, List.append_assoc, List.append_assoc]
      have := get_right (List.replicate f c₁) (V ++ (List.replicate h d₁ ++ winv (ctxR T).inv u)) t
      simp only [List.length_replicate] at this
      rw [this, List.getElem?_append_left ht]
    have hLd : ∀ j, j < h → (v ++ winv (ctxR T).inv u)[f + V.length + j]? = some d₁ := by
      intro j hj
      rw [hvf]
      have := get_right (List.replicate f c₁ ++ V) (List.replicate h d₁ ++ winv (ctxR T).inv u) j
      simp only [List.length_append, List.length_replicate] at this
      rw [show List.replicate f c₁ ++ V ++ List.replicate h d₁ ++ winv (ctxR T).inv u =
        (List.replicate f c₁ ++ V) ++ (List.replicate h d₁ ++ winv (ctxR T).inv u) by
          simp [List.append_assoc], this, List.getElem?_append_left (by simp; omega),
        List.getElem?_replicate]
      simp [hj]
    have hu0 : 0 < u.length := by nlinarith
    have hune : u ≠ [] := List.ne_nil_of_length_pos hu0
    have hva : f + V.length + h < n * a.length := by rw [hal, ← hvlen]; omega
    have hPl : Pref.length = (L₀ ++ cL).length + V.length + E3.length := by
      rw [hPref]; simp only [List.length_append]
    have hLu : (v ++ winv (ctxR T).inv u)[f + V.length + h]? =
        some ((ctxR T).inv (u.getLast hune)) := by
      rw [show f + V.length + h = v.length + 0 by omega, get_right]
      conv_lhs => rw [← List.dropLast_append_getLast hune]
      simp [winv]

    have hp := hc₀pos
    rw [hc₀l] at hp
    have hVp : f + 11 * b.length ≤ V.length := by
      norm_num at h2
      omega
    obtain ⟨A, hAdef⟩ : ∃ A, A + a.length = V.length := ⟨V.length - a.length, by rw [hal]; omega⟩
    have hPA : P₁.length + 1 ≤ (L₀ ++ cL).length + A := by
      have hcl' : eL ≤ cL.length + f := by rw [hcl]; exact hlenW
      simp only [List.length_append]
      rw [hal] at hAdef
      omega
    obtain ⟨K, hK⟩ : ∃ K, P₁.length + K = (L₀ ++ cL).length + A := ⟨(L₀ ++ cL).length + A - P₁.length, by omega⟩
    let F : ℕ → Option (Fin m × Bool) := fun t => pw cw (r + K + t)
    let G : ℕ → Option (Fin m × Bool) := fun t => pw (winv (ctxR T).inv a) (f + A + t)
    have hF : ∀ i, F (i + a.length) = F i := by
      intro i
      show pw cw (r + K + (i + a.length)) = pw cw (r + K + i)
      rw [← hc₀l, ← hlenc, ← Nat.add_assoc, pw_add_length]
    have hG : ∀ i, G (i + a.length) = G i := by
      intro i
      show pw (winv (ctxR T).inv a) (f + A + (i + a.length)) = pw (winv (ctxR T).inv a) (f + A + i)
      rw [← hc₀l, ← Nat.add_assoc, pw_add_length]
    have hFR : ∀ t, (L₀ ++ cL).length + A + t < P₁.length + w₁.length →
        F t = (Pref ++ y :: Z₁)[(L₀ ++ cL).length + A + t]? := by
      intro t ht
      have e := hRESw (K + t) (by omega)
      rw [show P₁.length + (K + t) = (L₀ ++ cL).length + A + t by omega] at e
      rw [e, hr _ (by omega)]
      show pw cw (r + K + t) = pw cw (r + (K + t))
      rw [Nat.add_assoc]
    have hGL : ∀ t, f + A + t < n * a.length →
        G t = (v ++ winv (ctxR T).inv u)[f + A + t]? := by
      intro t ht
      exact (hLP _ ht).symm
    have agree : ∀ t, t < a.length → F t = G t := by
      intro t ht
      rw [hFR t (by omega), hGL t (by omega),
        show (L₀ ++ cL).length + A + t = (L₀ ++ cL).length + (A + t) by omega,
        show f + A + t = f + (A + t) by omega, hRV _ (by omega),
        hLV _ (by omega)]
    have all := per_agree hF hG hp agree

    have hh2 : 2 * h < n := by omega
    have hg2 : 2 * g' < n := nS₁.2 d g' ⟨[], y :: Z₁, by simp⟩
    have red : 0 < h → 0 < g' → d₁ ≠ li d := by
      intro _ _
      apply compl_last T ha hmax hv hun
      · rw [hvf]
        obtain ⟨h0, rfl⟩ : ∃ h0, h = h0 + 1 := ⟨h - 1, by omega⟩
        rw [List.replicate_succ', ← List.append_assoc, List.getLast?_append]
        simp
      · obtain ⟨g0, rfl⟩ : ∃ g0, g' = g0 + 1 := ⟨g' - 1, by omega⟩
        simp [List.replicate_succ]
    have hsj := signedJoin_eqTen T hT hcan1 odd hn hh2 hg2 red
    rw [← hE3] at hsj
    unfold signedJoin at hsj
    by_cases hdd : d₁ = d
    · rw [if_pos hdd] at hsj
      by_cases hsmall : 2 * (h + g') < n
      ·
        rw [if_pos hsmall] at hsj
        have e1 := all (a.length + h)
        rw [hFR _ (by rw [hPl, hsj] at hcon; simp only [List.length_replicate] at hcon; omega),
          hGL _ (by omega),
          show (L₀ ++ cL).length + A + (a.length + h) = (L₀ ++ cL).length + V.length + h by omega,
          show f + A + (a.length + h) = f + V.length + h by omega,
          hRE _ (by rw [hsj]; simp; omega), hLu, hsj, List.getElem?_replicate] at e1
        simp only [show h < h + g' by omega, if_true, Option.some.injEq] at e1
        have hred : FreeGroup.IsReduced (L ++ u ++ (d₁ :: (List.replicate (g' - 1) d ++ y :: Z₁))) := by
          have := nA.1
          obtain ⟨g0, rfl⟩ : ∃ g0, g' = g0 + 1 := ⟨g' - 1, by omega⟩
          simpa [List.replicate_succ, hdd] using this
        exact reduced_junction hred hune (by rw [e1, ctxR_inv])
      ·
        rw [if_neg hsmall] at hsj
        have e1 := all a.length
        rw [hFR _ (by rw [hPl, hsj] at hcon; simp only [List.length_replicate] at hcon; omega),
          hGL _ (by omega),
          show (L₀ ++ cL).length + A + a.length = (L₀ ++ cL).length + V.length + 0 by omega,
          show f + A + a.length = f + V.length + 0 by omega,
          hRE _ (by rw [hsj]; simp; omega), hLd 0 (by omega), hsj, List.getElem?_replicate] at e1
        simp only [show 0 < n - (h + g') by omega, if_true, Option.some.injEq] at e1
        rw [hdd] at e1
        exact li_ne d e1
    ·
      rw [if_neg hdd] at hsj
      have e1 := all (a.length + h)
      rw [hFR _ (by rw [hPl, hsj] at hcon; simp only [List.length_replicate, List.length_append] at hcon ⊢; omega),
        hGL _ (by omega),
        show (L₀ ++ cL).length + A + (a.length + h) = (L₀ ++ cL).length + V.length + h by omega,
        show f + A + (a.length + h) = f + V.length + h by omega,
        hRE _ (by rw [hsj]; simp; omega), hLu, hsj] at e1
      have e2 := get_right (List.replicate h d₁) (List.replicate g' d) 0
      simp only [List.length_replicate, Nat.add_zero] at e2
      rw [e2, List.getElem?_replicate] at e1
      simp only [show 0 < g' by omega, if_true, Option.some.injEq] at e1
      have hred : FreeGroup.IsReduced (L ++ u ++ (d :: (List.replicate (g' - 1) d ++ y :: Z₁))) := by
        have := nA.1
        obtain ⟨g0, rfl⟩ : ∃ g0, g' = g0 + 1 := ⟨g' - 1, by omega⟩
        simpa [List.replicate_succ] using this
      exact reduced_junction hred hune (by rw [e1, ctxR_inv])
  obtain ⟨Bf, hBf, hS₁, hPB⟩ : ∃ Bf, Bf ≠ [] ∧ S₁ = Bf ++ y :: Z₁ ∧ (P₁ ++ w₁) ++ Bf = Pref := by
    rcases List.append_eq_append_iff.mp hres₁' with ⟨as, hQ, hS⟩ | ⟨cs, hQ, hS⟩
    · refine ⟨as, ?_, hS, hQ.symm⟩
      rintro rfl
      have := congrArg List.length hQ
      simp only [List.length_append, List.length_nil] at this
      omega
    · exfalso
      have := congrArg List.length hQ
      simp only [List.length_append] at this
      omega

  rw [hweq, hS₁] at hMw
  have hMA : (ctxR T).MaxOcc P₁ (x₁ ++ v' ++ y₁) (Bf ++ y' :: Z₂) := hMw.change_right hBf
  have hcomm : P₁ ++ (x₁ ++ v' ++ y₁) ++ (Bf ++ y' :: Z₂) =
      (ctxR T).can (L ++ v ++ (List.replicate g' d ++ y' :: Z₂)) := by
    rw [hres₂, ← hPB, hweq]
    simp [List.append_assoc]
  have hMB : (ctxR T).MaxOcc P₂ (xq ++ vq' ++ yq) S₂ := by
    rw [← hwqeq]
    exact hMq
  have hid := hC.hat_ident hc₀ Tt Tq hLh hkhs hδ hMA hLq hRq hvqs hδq hMB hcomm
  rw [hwqeq, hweq, hid]

end Hat

end

section

open Sp12R Low RankR Ind RankCtx S71 S71b S71c L510

variable {m n : ℕ}

section Transfer

open Blk

variable (T : TowerFull m n 10 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

variable {ι : Type*} [DecidableEq ι]

include hT hcan1 in
theorem hat_transfer_syll10 (odd : n % 2 = 1) (hn : 377 ≤ n)
    {s t : TState ι (Fin m × Bool)} (hs : s.InvG (ctxR T))
    (hnd : s.labels.Nodup) (ht : t.InvG (ctxR T)) (hndt : t.labels.Nodup) (hBs : s.Bounded (ctxR T))
    {D : ι → Prop} {Z : Wd m} (h : PSim (ctxR T) s t D Z) {γ : List ι} (hγ : γ.Nodup)
    (hγD : ∀ a ∈ γ, D a) {mL : ι} (hm : D mL) (hmγ : mL ∉ γ)
    (hbefγ : ∀ ℓ ∈ γ, Before ℓ mL s.labels)
    {P₀ x₀ k₀ y₀ S₀ b₀ x₀' k₀' y₀' S₀' b₀' : Wd m} (ho₀ : s.Occ (ctxR T) mL P₀ x₀ k₀ y₀ S₀ b₀)
    (ho₀' : t.Occ (ctxR T) mL P₀ x₀' k₀' y₀' S₀' b₀')
    {Z₁ Z₂ : Wd m} {x0 y0 : Fin m × Bool} {g : ℕ} (hg : 1 ≤ g) (hxy : y0.1 ≠ x0.1)
    (hS₀ : S₀ = List.replicate g x0 ++ y0 :: Z₁)
    (hS₀' : S₀' = List.replicate g x0 ++ y0 :: Z₂)
    {P x k y S b x' k' y' S' b' : Wd m} (ho : (s.run (ctxR T) γ).Occ (ctxR T) mL P x k y S b)
    (ho' : (t.run (ctxR T) γ).Occ (ctxR T) mL P x' k' y' S' b') (hu : x ++ k ++ y = x' ++ k' ++ y')
    {P₁ w₁ S₁ P₂ w₂ S₂ : Wd m}
    (H₁ : (ctxR T).HatOcc P (x ++ k ++ y) S P₁ w₁ S₁) (H₂ : (ctxR T).HatOcc P (x' ++ k' ++ y') S' P₂ w₂ S₂) :
    w₂ = w₁ := by
  have K : TC.Std (ctxR T) := ctxR_std T (by omega) (by omega)
  have hms : mL ∈ s.labels := (h.mem mL hm).1
  have hmt : mL ∈ t.labels := (h.mem mL hm).2
  have hnosucc : ∀ ℓ ∈ γ, succOf mL s.labels ≠ some ℓ := fun ℓ hℓ e =>
    before_asymm _ hnd (before_of_succOf _ e) (hbefγ ℓ hℓ)
  obtain ⟨ek, eyS⟩ := run_keep_right K γ s hs hnd hγ hmγ hbefγ ho₀ ho
  obtain ⟨Pr, xr, yr, Sr, br, hor, -, -, -, -, hyr⟩ :=
    TState.occ_run K.ax K.S1 K.Sle K.τS hγ hmγ s hs ho₀
  obtain ⟨-, -, -, hyy, -, -⟩ := TState.occ_unique K.ax ho hor
  have hyl : y.length = y₀.length := by rw [hyy]; exact hyr hnosucc
  obtain ⟨-, hSS⟩ := List.append_inj eyS hyl
  have hbefγt : ∀ ℓ ∈ γ, Before ℓ mL t.labels := by
    intro ℓ hℓ
    obtain ⟨Pℓ, xℓ, kℓ, yℓ, Sℓ, bℓ, hoℓ⟩ := TState.occ_exists hs (h.mem ℓ (hγD ℓ hℓ)).1
    obtain ⟨-, xℓ', kℓ', yℓ', Sℓ', bℓ', hoℓ', -⟩ := h.occ ℓ (hγD ℓ hℓ) Pℓ xℓ kℓ yℓ Sℓ bℓ hoℓ
    have hne : ℓ ≠ mL := fun e => hmγ (e ▸ hℓ)
    exact TC.before_transfer K hs hnd ht hndt (hbefγ ℓ hℓ) (h.mem ℓ (hγD ℓ hℓ)).2 hmt hne hoℓ
      ho₀ hoℓ' ho₀'
  have hnosucct : ∀ ℓ ∈ γ, succOf mL t.labels ≠ some ℓ := fun ℓ hℓ e =>
    before_asymm _ hndt (before_of_succOf _ e) (hbefγt ℓ hℓ)
  obtain ⟨ek', eyS'⟩ := run_keep_right K γ t ht hndt hγ hmγ hbefγt ho₀' ho'
  obtain ⟨Pr', xr', yr', Sr', br', hor', -, -, -, -, hyr'⟩ :=
    TState.occ_run K.ax K.S1 K.Sle K.τS hγ hmγ t ht ho₀'
  obtain ⟨-, -, -, hyy', -, -⟩ := TState.occ_unique K.ax ho' hor'
  have hyl' : y'.length = y₀'.length := by rw [hyy']; exact hyr' hnosucct
  obtain ⟨-, hSS'⟩ := List.append_inj eyS' hyl'
  obtain ⟨hM, hcr, hfc, hkc⟩ := occAux_data _ _ _ ho
  have hA : P ++ (x ++ k ++ y) ++ S ∈ (ctxR T).Can := by
    rw [← TState.occ_word ho]
    exact (TState.invG_run K.ax K.S1 K.Sle K.τS γ s hs).1
  have h1 : ((ctxR T).τ + 1) * b.length ≤ (x ++ k ++ y).length := by
    simp only [List.length_append]
    omega
  have hμ := mu_run K.ax K.S1 K.Sle K.τS hs hnd hBs ho₀ hγ hmγ ho
  have hA₂ : P ++ (x' ++ k' ++ y') ++ S' ∈ (ctxR T).Can := by
    rw [← TState.occ_word ho']
    exact (TState.invG_run K.ax K.S1 K.Sle K.τS γ t ht).1
  rw [hSS, hS₀] at hA hM H₁
  rw [hSS', hS₀', ← hu] at H₂ hA₂
  exact hat_local_right_syll210 T hT hcan1 odd hn hg hxy hxy hA hA₂ hM hcr hfc h1 hμ H₁ H₂

end Transfer

section Sides

open Thin

variable (T : TowerFull m n 10 0 ((1 : ℕ) : ℕ∞)) (hT : T.toTower.RelSpecUpTo 1)
  (hcan1 : ∀ X, T.can 1 X = can1 n X)

include hT hcan1 in
theorem side_dir_syll10 (odd : n % 2 = 1) (hn : 377 ≤ n) {s t : TState ℕ (Fin m × Bool)}
    (hs : s.InvG (ctxR T)) (hnd : s.labels.Nodup) (ht : t.InvG (ctxR T)) (hndt : t.labels.Nodup)
    (hBs : s.Bounded (ctxR T)) (hBt : t.Bounded (ctxR T)) {D : ℕ → Prop} {Z : Wd m}
    (h : PSim (ctxR T) s t D Z) {W : List ℕ}
    (hWD : ∀ c ∈ W, D c) {ℓ : ℕ} (hℓ : ℓ ∈ W) (hbef : ∀ c ∈ W, c ≠ ℓ → Before c ℓ s.labels)
    {P₀ x₀ k₀ y₀ S₀ b₀ x₀' k₀' y₀' S₀' b₀' : Wd m} (ho₀ : s.Occ (ctxR T) ℓ P₀ x₀ k₀ y₀ S₀ b₀)
    (ho₀' : t.Occ (ctxR T) ℓ P₀ x₀' k₀' y₀' S₀' b₀')
    {Z₁ Z₂ : Wd m} {x0 y0 : Fin m × Bool} {g : ℕ} (hg : 1 ≤ g) (hxy : y0.1 ≠ x0.1)
    (hS₀ : S₀ = List.replicate g x0 ++ y0 :: Z₁) (hS₀' : S₀' = List.replicate g x0 ++ y0 :: Z₂)
    {ρ : List ℕ} (nρ : ρ.Nodup) (hρ : ∀ c ∈ ρ, c ∈ W) {i : ℕ} (hi : i ∈ W) {z : Wd m}
    {B : ℕ} (hz : s.Side (ctxR T) ρ i z B) : t.Side (ctxR T) ρ i z B := by
  have K : TC.Std (ctxR T) := ctxR_std T (by omega) (by omega)
  have hSτ : (ctxR T).S ≤ (ctxR T).τ := by rw [ctxR_S, ctxR_τ]
  have hρD : ∀ c ∈ ρ, D c := fun c hc => hWD c (hρ c hc)
  by_cases hℓρ : ℓ ∈ ρ
  · by_cases hiℓ : i = ℓ
    · subst hiℓ
      rw [TState.side_of_mem hℓρ] at hz
      obtain ⟨P, x, k, y, S, b, P', S', ho, hH, hB⟩ := hz
      have hγ := nρ.erase i
      have hiγ : i ∉ ρ.erase i := not_mem_erase_self nρ i
      have hγD : ∀ c ∈ ρ.erase i, D c := fun c hc => hρD c (List.mem_of_mem_erase hc)
      have hbefγ : ∀ c ∈ ρ.erase i, Before c i s.labels := fun c hc =>
        hbef c (hρ c (List.mem_of_mem_erase hc)) (fun e => hiγ (e ▸ hc))
      obtain ⟨Z', h'⟩ := psim_run K (ρ.erase i) hs hnd ht hndt h hγ hγD
        (fun c hc => ⟨i, hWD i hℓ, hiγ, hbefγ c hc⟩)
      obtain ⟨-, x', k', y', S₂, b', ho', hu⟩ := h'.occ i ⟨hWD i hℓ, hiγ⟩ P x k y S b ho
      obtain ⟨z', B', hz'⟩ := TState.side_exists K.ax K.S1 K.Sle K.τS ht hndt hBt
        (h.mem i (hWD i hℓ)).2 nρ
      rw [TState.side_of_mem hℓρ] at hz'
      obtain ⟨Q, x₂, k₂, y₂, S₃, b₂, Q', T', ho₂, hH₂, -⟩ := hz'
      obtain ⟨eQ, ex, ek, ey, eS, -⟩ := TState.occ_unique K.ax ho' ho₂
      subst eQ ex ek ey eS
      have hzz := hat_transfer_syll10 T hT hcan1 odd hn hs hnd ht hndt hBs h hγ hγD (hWD i hℓ) hiγ
        hbefγ ho₀ ho₀' hg hxy hS₀ hS₀' ho ho' hu hH hH₂
      subst hzz
      obtain ⟨-, hbr, hfb, hkb⟩ := occAux_data _ _ _ ho
      obtain ⟨-, hbr', hfb', -⟩ := occAux_data _ _ _ ho'
      have hbb : b'.length = b.length := K.ax.root_length_eq hbr hbr' hfb
        (by rw [hu]; exact hfb') (by simp only [List.length_append]; omega)
      rw [TState.side_of_mem hℓρ]
      exact ⟨P, x', k', y', S₂, b', Q', T', ho', hH₂, by rw [hB, hbb]⟩
    · exact side_transfer_last K hSτ hs hnd ht hndt hBs hBt h nρ hρD hℓρ
        (fun b hb hbne => hbef b (hρ b hb) hbne) (hWD i hi) (hbef i hi hiℓ) hz
  · by_cases hiℓ : i = ℓ
    · subst hiℓ
      exact side_transfer_unturned K hs hnd ht hndt h nρ hρD
        (fun c hc => ⟨i, hWD i hℓ, hℓρ, hbef c (hρ c hc) (fun e => hℓρ (e ▸ hc))⟩)
        (hWD i hℓ) hℓρ hz
    · exact L510.side_transfer K hs hnd ht hndt hBs hBt h nρ hρD (hWD ℓ hℓ) hℓρ
        (fun c hc => hbef c (hρ c hc) (fun e => hℓρ (e ▸ hc))) (hWD i hi) (hbef i hi hiℓ) hz

private theorem drop_after {X R P w S : Wd m} (h : X ++ R = P ++ w ++ S)
    (lt : P.length + w.length ≤ X.length) : S = X.drop (P.length + w.length) ++ R := by
  have e1 : S = (P ++ w ++ S).drop (P ++ w).length := by rw [List.drop_left]
  rw [e1, ← h, List.drop_append_of_le_length (by simp only [List.length_append]; omega),
    List.length_append]

include hT hcan1 in
theorem prefix_sides10 (odd : n % 2 = 1) (hn : 377 ≤ n) {X R R' : Wd m}
    (H : (ctxR T).WordHyp 53 (X ++ R)) (H' : (ctxR T).WordHyp 53 (X ++ R'))
    {W T₁ T₂ : List ℕ}
    (e₁ : (TState.ofWord (ctxR T) 53 (X ++ R)).labels = W ++ T₁)
    (e₂ : (TState.ofWord (ctxR T) 53 (X ++ R')).labels = W ++ T₂)
    (en : ∀ i ∈ W, EndIn (ctxR T) 53 (X ++ R) X i)
    {z : ℕ} (zW : z ∈ W) (zmax : ∀ i ∈ W, i ≤ z) {v : Wd m}
    (ov : OccAt (ctxR T) 53 (X ++ R) z v)
    (two : ¬ P719a.Lr (X.drop (z + v.length))) :
    SideEqOn ((TState.ofWord (ctxR T) 53 (X ++ R)).sys (ctxR T))
      ((TState.ofWord (ctxR T) 53 (X ++ R')).sys (ctxR T)) (· ∈ W) := by
  classical
  have K : TC.Std (ctxR T) := ctxR_std T (by omega) (by omega)
  have sim := psim_ofWord K.ax H H'
  have sim' := psim_ofWord K.ax H' H
  have D₁ : ∀ i ∈ W, InX (ctxR T) 53 (X ++ R) X i := fun i hi => inX_of_endIn K.ax H (en i hi)
  have D₂ : ∀ i ∈ W, InX (ctxR T) 53 (X ++ R') X i := fun i hi =>
    inX_of_endIn K.ax H' (en i hi).transfer
  have zm : z ∈ (TState.ofWord (ctxR T) 53 (X ++ R)).labels := by
    rw [e₁]; exact List.mem_append_left _ zW
  obtain ⟨P₀, x, k₀, y, S₀, b₀, o⟩ := TState.occ_exists (TState.ofWord_invG K.ax H) zm
  obtain ⟨-, x', k', y', S₁, b', o', eu⟩ := sim.occ z (D₁ _ zW) P₀ x k₀ y S₀ b₀ o
  obtain ⟨pz, long⟩ := TState.ofWord_occ K.ax H o
  obtain ⟨-, long'⟩ := TState.ofWord_occ K.ax H' o'
  have hv : v = x ++ k₀ ++ y := OccAt.unique ov ⟨P₀, S₀, long, pz⟩
  have hlt : z + v.length < X.length := by
    obtain ⟨u', S', hl, hlt⟩ := en z zW
    have hu' : u' = v := OccAt.unique ⟨_, S', hl, by rw [List.length_take]; have := ov.end_le; omega⟩ ov
    rw [← hu']; exact hlt
  have nX : FreeGroup.IsReduced (X.drop (z + v.length)) :=
    FreeGroup.IsReduced.infix ((Rank2.mem_Can_ctxR1 T hcan1 odd (by omega)).mp H.can).1
      ((List.drop_suffix _ _).isInfix.trans (List.prefix_append X R).isInfix)
  obtain ⟨g, x0, y0, N, hg, hxy, hN⟩ := syll_split nX two
  have hS₀ : S₀ = List.replicate g x0 ++ y0 :: (N ++ R) := by
    rw [drop_after long.1 (by rw [pz, ← hv]; omega), pz, ← hv, hN]; simp
  have hS₁ : S₁ = List.replicate g x0 ++ y0 :: (N ++ R') := by
    rw [drop_after long'.1 (by rw [pz, ← eu, ← hv]; omega), pz, ← eu, ← hv, hN]; simp
  have ord₁ := TState.ofWord_sorted K.ax H
  have ord₂ := TState.ofWord_sorted K.ax H'
  have bef {J : Wd m} {tail : List ℕ} (ord : (TState.ofWord (ctxR T) 53 (X ++ J)).labels.Pairwise (· < ·))
      (l : (TState.ofWord (ctxR T) 53 (X ++ J)).labels = W ++ tail) (i) (hi : i ∈ W) (ne : i ≠ z) :
      Before i z (TState.ofWord (ctxR T) 53 (X ++ J)).labels :=
    (before_iff_lt _ ord (l ▸ List.mem_append_left _ hi) (l ▸ List.mem_append_left _ zW)).mpr
      (lt_of_le_of_ne (zmax i hi) ne)
  intro ρ nd sub i hi v₀ B
  constructor
  · exact side_dir_syll10 T hT hcan1 odd hn (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H)
      (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H') (TState.ofWord_bounded K.ax H)
      (TState.ofWord_bounded K.ax H') sim D₁ zW (bef ord₁ e₁) o o' hg hxy hS₀ hS₁ nd sub hi
  · exact side_dir_syll10 T hT hcan1 odd hn (TState.ofWord_invG K.ax H') (TState.ofWord_nodup K.ax H')
      (TState.ofWord_invG K.ax H) (TState.ofWord_nodup K.ax H) (TState.ofWord_bounded K.ax H')
      (TState.ofWord_bounded K.ax H) sim' D₂ zW (bef ord₂ e₂) o' o hg hxy hS₁ hS₀ nd sub hi

end Sides

end

end BurnsideOdd.RankPlacement
