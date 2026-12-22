import BurnsideOdd.Tau10.LayoutReduction_prefixB
import BurnsideOdd.Tau10.WindowLayout_raw
import BurnsideOdd.Tau10.WindowLayout_prefix

namespace BurnsideOdd.LayoutReduction

open RankR RankCtx Ind GapMid Sp12C L510 S71 S71b S71c S71d RunCls Loc4 Sp12X

theorem win_pre {α : Type*} {X W : List α} (h : X <+: W) {i l : ℕ} (hl : i + l ≤ X.length) :
    S71b.win W i l = S71b.win X i l := by
  obtain ⟨r, rfl⟩ := h
  unfold S71b.win
  rw [List.drop_append_of_le_length (by omega)]
  exact List.take_append_of_le_length (by simp; omega)

theorem cut_facts {pp A qq c s₁ s₀ S : ℕ} (hc : c = s₀ + S)
    (h : s₁ = s₀ + (S + (max pp (min A qq) - pp))) :
    ∃ M, s₁ = c + (M - pp) ∧ ((M = pp ∧ (A ≤ pp ∨ qq ≤ pp)) ∨
      (pp ≤ M ∧ ((M = A ∧ A ≤ qq) ∨ (M = qq ∧ qq ≤ A)))) :=
  ⟨max pp (min A qq), by omega, by omega⟩

variable {m n k : ℕ} (T : TowerFull m n 10 0 (k : ℕ∞))

set_option maxHeartbeats 1600000 in
theorem prefix_excluded10 (hodd : n%2=1) (hn : 377≤n) (hk : 1≤k)
    (hT : T.toTower.RelSpecUpTo k) {A B A'' E V a₀ a₁ G L R : Wd m} {kr mm : ℕ}
    (pre : Pre T (tieCR T) (T.dec k) A B A'' E [] V a₀ a₁ G kr mm 10 L R)
    (choice : 11 ≤ mm ∨ Tight T V) : False := by
  let dec := T.dec k
  have hC : (ctxR T).Axioms := (hyps T (by omega) (by omega) (by omega)).1
  have scan0 := prefix_scan T dec (by omega) hodd hn hk hT pre.1
  have e115 : (((11*10+5 : ℕ)) : ℚ) = 115 := by norm_num
  rw [e115] at scan0
  have scan : A'' ++ E ++ [] ∈ S47.SCan (ctxR T) ((n:ℚ)-115) := scan0
  obtain ⟨X,L₀,M,R₀,s₀,s₃,pp,qq,S₀,S₁,win,-⟩ := win_data T dec (by omega) hodd hn hT pre
  have raw := WindowLayout.raw_four T dec hn win
  obtain ⟨fw,stE,-,leftFl,rightBound,rightFrac,leftFrac,-⟩ := win
  obtain ⟨eX, -, -, anc'⟩ := fw.2.2.2.2.2.1
  have hLMR : L₀ = A'' ∧ M = E ∧ R₀ = [] := by
    rcases anc' with ⟨-,h1,h2,h3⟩ | ⟨bad,-⟩
    · exact ⟨h1,h2,h3⟩
    · exact absurd scan0 bad
  obtain ⟨h1,h2,h3⟩ := hLMR
  subst L₀
  subst M
  subst R₀
  subst X
  have raw' : ∃ g, g+3 ≤ 8 ∧ s₀+S₀.length ≤ q0 T dec A'' E [] L + kr % V.length + g*V.length ∧
      q0 T dec A'' E [] L + kr % V.length + (g+3)*V.length + (w0 a₀ a₁ mm).length ≤
        s₀+S₀.length+(qq-pp) := raw
  clear raw
  obtain ⟨inst,nr,data,word,-,-,can,noLong⟩ := id fw

  have hVl : 0 < V.length := nr.1.length_pos
  have yl : (V.rotate kr).length = V.length := List.length_rotate _ _
  have eqY : V.rotate kr = w0 a₀ a₁ mm ++ G := data.2.2.2.1
  have hap : 0 < (a₀ ++ a₁).length := (hC.root_primitive _ data.1).length_pos
  have wlen : (w0 a₀ a₁ mm).length = mm * (a₀ ++ a₁).length + a₀.length := by
    simp only [w0, List.length_append, GapMid.length_pw]
  have wle : (w0 a₀ a₁ mm).length ≤ V.length := by
    have h : (V.rotate kr).length = (w0 a₀ a₁ mm).length + G.length := by
      rw [eqY]; exact List.length_append
    omega
  have h10mm : 10 * (a₀ ++ a₁).length ≤ mm * (a₀ ++ a₁).length :=
    Nat.mul_le_mul_right _ data.2.2.1
  have wpos : 0 < (w0 a₀ a₁ mm).length := by
    have := Nat.mul_le_mul_right (a₀ ++ a₁).length (show 1 ≤ 10 by omega); omega
  have pin : GapMid.pw (a₀ ++ a₁) 10 <:+: w0 a₀ a₁ mm := pw_infix_of_le (a₀ ++ a₁) data.2.2.1 a₀
  have Zlen : (A'' ++ E ++ []).length = A''.length + E.length := by simp

  obtain ⟨hs03,hs3C,hpq,hqZ,stretch,side0,side1,-,-⟩ := stE.1
  have parts : S71d.seg (Cw T dec A'' E []) s₀ s₃ =
      S₀ ++ (S71d.seg (A'' ++ E ++ []) pp qq ++ S₁) := by
    simpa only [List.append_assoc] using stretch
  obtain ⟨first,rest⟩ := GapMid.seg_split _ S₀ _ hs03 hs3C parts
  have oldLen := GapMid.length_seg (A'' ++ E ++ []) hpq hqZ
  have stretchLen := GapMid.length_seg _ hs03 hs3C
  rw [parts, List.length_append, List.length_append, oldLen] at stretchLen
  obtain ⟨c, hc⟩ : ∃ c, c = s₀ + S₀.length := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = c + (qq - pp) := ⟨_, rfl⟩
  rw [← hc] at first rest raw'
  rw [← hb] at raw'
  have cs : c ≤ s₃ := by omega
  obtain ⟨old,last⟩ := GapMid.seg_split _ (S71d.seg (A'' ++ E ++ []) pp qq) S₁ cs hs3C rest
  rw [oldLen, ← hb] at old last
  have bC : b ≤ (Cw T dec A'' E []).length := by omega
  have cb : c ≤ b := by omega
  have eqEnd : pp + (b - c) = qq := by omega
  have align : ∀ i l, c ≤ i → i + l ≤ b →
      S71d.seg (Cw T dec A'' E []) i (i + l) =
        S71d.seg (A'' ++ E ++ []) (pp + (i - c)) (pp + (i - c) + l) := fun i l lo hi =>
    L718.seg_aligned bC cb (by rw [eqEnd]; exact hqZ) (by rw [eqEnd]; exact old) lo hi
  obtain ⟨s₁, cut₁⟩ : ∃ s₁, s₁ = s₀ + (S₀.length + (WinLow.cut1 A'' pp qq - pp)) := ⟨_, rfl⟩
  have hcut : WinLow.cut1 A'' pp qq = max pp (min A''.length qq) := rfl
  have cutv : s₁ = s₀ + (S₀.length + (max pp (min A''.length qq) - pp)) := by rw [← hcut]; exact cut₁
  obtain ⟨M, hs1, hMc⟩ := cut_facts hc cutv
  clear cutv cut₁ hcut
  have s1b : c ≤ s₁ ∧ s₁ ≤ b := by omega
  obtain ⟨winSpell,hCq⟩ := WindowStream.pre_window T pre
  change S71d.seg (Cw T dec A'' E []) (q0 T dec A'' E [] L)
    (q0 T dec A'' E [] L + 10*V.length) = GapMid.pw V 10 at winSpell
  change q0 T dec A'' E [] L + 10*V.length ≤ (Cw T dec A'' E []).length at hCq

  have word' : P719.mid (rankData T (tieCR T) dec) A'' E [] = L ++ GapMid.pw V (10-1+1) ++ R := by
    rw [Nat.sub_add_cancel (by omega)]; exact word
  obtain ⟨U,W₀,frame,offset⟩ := CoreWide.block_of_midWide T dec kr hVl word'
  have op : U.length = q0 T dec A'' E [] L + kr % V.length := offset
  have rm := Nat.mod_lt kr hVl
  have spellAt : ∀ j K, j + K + 1 ≤ 10 - 1 →
      S71d.seg (Cw T dec A'' E []) (U.length + j * V.length)
        (U.length + j * V.length + (Pat (V.rotate kr) (w0 a₀ a₁ mm) K).length) =
          Pat (V.rotate kr) (w0 a₀ a₁ mm) K := by
    intro j K h
    obtain ⟨S, hS, hl⟩ := CoreWide.core_word frame eqY h
    have e := GapMid.seg_eq hS
    rwa [hl, yl] at e
  have wAt : ∀ j, j + 1 ≤ 10 - 1 →
      S71d.seg (Cw T dec A'' E []) (U.length + j * V.length)
        (U.length + j * V.length + (w0 a₀ a₁ mm).length) = w0 a₀ a₁ mm := by
    intro j h
    have e := spellAt j 0 (by omega)
    rwa [GapMid.pat_zero] at e
  have lenPat : ∀ K, (Pat (V.rotate kr) (w0 a₀ a₁ mm) K).length =
      K * V.length + (w0 a₀ a₁ mm).length := fun K => by rw [length_pat, yl]
  have zz : ∀ i j, (i + j) * V.length = i * V.length + j * V.length := fun i j => Nat.add_mul i j _

  have noW : ∀ S' : Wd m, SideBit T S' → ¬ w0 a₀ a₁ mm <:+: S' := by
    intro S' hS' hsub
    rcases hS' with rfl | ⟨D', hD', hSD⟩
    · have := hsub.length_le; simp only [List.length_nil] at this; omega
    · exact side_noPow T hC hD' hSD data.1 (pin.trans hsub)
  have nS0 : ∀ j, j ≤ 10 - 2 → s₀ ≤ U.length + j * V.length →
      U.length + j * V.length + (w0 a₀ a₁ mm).length ≤ c → False := by
    intro j hj h1 h2
    apply noW S₀ side0
    rw [← wAt j (by omega), ← first]
    exact S71d.seg_sub _ h1 h2
  have nS1 : ∀ j, j ≤ 10 - 2 → b ≤ U.length + j * V.length →
      U.length + j * V.length + (w0 a₀ a₁ mm).length ≤ s₃ → False := by
    intro j hj h1 h2
    apply noW S₁ side1
    rw [← wAt j (by omega), ← last]
    exact S71d.seg_sub _ h1 h2
  have hE_seg : S71d.seg (A'' ++ E ++ []) A''.length (A''.length + E.length) = E :=
    GapMid.seg_eq rfl
  have nE : ∀ j, j ≤ 10 - 2 → s₁ ≤ U.length + j * V.length →
      U.length + j * V.length + (w0 a₀ a₁ mm).length ≤ b → False := by
    intro j hj h1 h2
    have al := align (U.length + j * V.length) (w0 a₀ a₁ mm).length (by omega) h2
    rw [wAt j (by omega)] at al
    have sub : S71d.seg (A'' ++ E ++ []) (pp + (U.length + j * V.length - c))
        (pp + (U.length + j * V.length - c) + (w0 a₀ a₁ mm).length) <:+: E := by
      have h := S71d.seg_sub (A'' ++ E ++ []) (i := A''.length) (j := A''.length + E.length)
        (i' := pp + (U.length + j * V.length - c))
        (j' := pp + (U.length + j * V.length - c) + (w0 a₀ a₁ mm).length)
        (by omega) (by omega)
      rwa [hE_seg] at h
    have hw' : w0 a₀ a₁ mm <:+: E := by rw [al]; exact sub
    exact E_noPow T hk (by omega) hC inst.1.2.2.2.2.1 data.1 (pin.trans hw')

  have fshort : ∀ t t', q0 T dec A'' E [] L ≤ t → t ≤ t' →
      t' ≤ q0 T dec A'' E [] L + 10 * V.length →
      (∃ b' ∈ (ctxR T).Root, FracPower b' (S71d.seg (Cw T dec A'' E []) t t')) →
      t' - t < V.length + 10 * (a₀ ++ a₁).length := fun t t' h1 h2 h3 hf =>
    frac_short T hC nr data winSpell h1 h2 h3 hCq hf
  have fL : q0 T dec A'' E [] L < s₀ → ∀ i, i + 1 ≤ 10 - 2 →
      q0 T dec A'' E [] L ≤ U.length + i * V.length →
      U.length + (i+1) * V.length + (w0 a₀ a₁ mm).length ≤ s₀ → False := by
    intro late i hi h1 h2
    obtain ⟨b', hb', hf⟩ := leftFrac late
    have e1 := zz i 1
    have h := fshort (U.length + i * V.length) (U.length + (i+1) * V.length + (w0 a₀ a₁ mm).length)
      h1 (by omega) (by omega)
      ⟨b', hb', S71.fracPower_infix hf (S71d.seg_sub _ h1 h2)⟩
    omega
  have fR : s₃ < q0 T dec A'' E [] L + 10 * V.length → ∀ i, i + 1 ≤ 10 - 2 →
      s₃ ≤ U.length + i * V.length →
      U.length + (i+1) * V.length + (w0 a₀ a₁ mm).length ≤ q0 T dec A'' E [] L + 10 * V.length →
      False := by
    intro inside i hi h1 h2
    obtain ⟨b', hb', hf⟩ := rightFrac inside.le
    have e1 := zz i 1
    have h := fshort (U.length + i * V.length) (U.length + (i+1) * V.length + (w0 a₀ a₁ mm).length)
      (by omega) (by omega) h2
      ⟨b', hb', S71.fracPower_infix hf (S71d.seg_sub _ h1 h2)⟩
    omega
  have hz : ∀ j, (fun j => U.length + j * V.length) (j+1) =
      (fun j => U.length + j * V.length) j + V.length := fun j => by
    simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  have hend : (fun j => U.length + j * V.length) (10 - 2) + (w0 a₀ a₁ mm).length ≤
      q0 T dec A'' E [] L + 10 * V.length := by
    simp only; omega

  obtain ⟨j₁, hj₁c, hj₁3, hj₁clip, -, hj₁bad⟩ :=
    count_left (z := fun j => U.length + j * V.length) (q := q0 T dec A'' E [] L) (N := 10 - 2)
      hz wle (by simp only [Nat.zero_mul, Nat.add_zero]; omega) (by omega) nS0 fL
  beta_reduce at hj₁c hj₁bad hend
  have right : ∀ i, i ≤ 10 - 2 → s₁ < U.length + i * V.length + (w0 a₀ a₁ mm).length →
      10 - 2 < i + 4 ∧ (q0 T dec A'' E [] L + 10 * V.length ≤ s₃ → 10 - 2 < i + 2) ∧
        (i + 3 = 10 - 2 → s₃ < q0 T dec A'' E [] L + 10 * V.length ∧
          s₃ ≤ U.length + (10 - 2) * V.length) := fun i hi hs =>
    count_right (z := fun j => U.length + j * V.length) hz wle hend nE nS1 fR hi hs

  have guard : c < s₁ → ∃ P u S, Turned T (tieCR T) (A'' ++ E ++ []) P u S ∧
      P.length + u.length ≤ pp := by
    intro h
    have ppL : pp < A''.length := by omega
    have ppq : pp < qq := by omega
    obtain ⟨P,u,S,E₂,tr,-,sideWord⟩ := stE.2 ppL ppq
    have su := congrArg List.length tr.1.1
    rw [sideWord] at su
    simp only [List.length_append, List.length_drop, List.length_nil] at su
    exact ⟨P,u,S,tr,by omega⟩
  have toZ : ∀ j l, 0 < l → c ≤ j → j + l ≤ s₁ →
      S71d.seg (Cw T dec A'' E []) j (j + l) =
        S71d.seg (A'' ++ E ++ []) (pp + (j - c)) (pp + (j - c) + l) ∧
      pp + (j - c) + l ≤ A''.length := by
    intro j l hl h1 h2
    refine ⟨align j l h1 (by omega), ?_⟩
    omega
  have landed {j : ℕ} {K : Wd m} (hp : 0<K.length) (lo : c≤j) (hi : j+K.length≤s₁)
      (spell : S71d.seg (Cw T dec A'' E []) j (j+K.length)=K) :
      ∃ (D P u S : Wd m), D++K <+: A'' ++ E ++ [] ∧ D++K <+: A ∧
        Turned T (tieCR T) (A'' ++ E ++ []) P u S ∧ P.length ≤ D.length ∧
          D.length = pp + (j - c) := by
    obtain ⟨aligned,land⟩ := toZ j K.length hp lo hi
    obtain ⟨x, hx⟩ : ∃ x, x = pp+(j-c) := ⟨_, rfl⟩
    rw [← hx] at aligned land
    have fits : x+K.length ≤ (A'' ++ E ++ []).length := by omega
    have read : A'' ++ E ++ [] = (A'' ++ E ++ []).take x ++ K ++ (A'' ++ E ++ []).drop (x+K.length) :=
      L718.eq_of_seg (aligned.symm.trans spell) fits
    have pz : (A'' ++ E ++ []).take x ++ K <+: A'' ++ E ++ [] := ⟨_,read.symm⟩
    have plen : ((A'' ++ E ++ []).take x).length=x := by rw [List.length_take];omega
    have pa : (A'' ++ E ++ []).take x ++ K <+: A'' := List.prefix_of_prefix_length_le pz
      (show A'' <+: A'' ++ E ++ [] from (List.prefix_append _ _).trans (List.prefix_append _ _)) (by
        rw [List.length_append,plen]; exact land)
    obtain ⟨P,u,S,tr,before⟩ := guard (by omega)
    exact ⟨_,P,u,S,pz,pa.trans inst.1.2.2.1,tr,by rw [plen];omega,by rw [plen, hx]⟩
  have short := WindowStream.stream_short T hn pre
  have vr : V ∉ (ctxR T).Root := fun r => nr.2.2.2 ((mem_root T).1 r)
  rcases choice with thick | tight
  · obtain ⟨i,pass⟩ := WindowBranches.thick_passing T hn (V:=V) (a₀:=a₀) (a₁:=a₁) (G:=G)
      (kr:=kr) (mm:=mm) nr data thick
    let Y := V.rotate i
    let v := V.length
    let q := q0 T dec A'' E [] L
    let C := Cw T dec A'' E []
    have ylen : Y.length=v := List.length_rotate ..
    obtain ⟨U',W',frame',off'⟩ := CoreWide.block_of_midWide T dec i hVl (N:=9) word'
    let z := fun j : ℕ => U'.length+j*v
    have start : q≤z 0 := by
      change U'.length = q + i%v at off'
      simp [z,off']
    have stop : z 9≤q+10*v := by
      change U'.length = q + i%v at off'
      have offlt : i%v<v := Nat.mod_lt i hVl
      dsimp only [z]
      omega
    have next (j : ℕ) : z j+Y.length=z (j+1) := by
      simp [z, ylen, Nat.add_mul, Nat.add_assoc]
    have lap (j N : ℕ) (room : j+N≤9) :
        S71d.seg C (z j) (z j+(GapMid.pw Y N).length)=GapMid.pw Y N := by
      have h : 9=j+N+(9-(j+N)) := by omega
      have eq := frame'
      rw [h,GapMid.pw_add,GapMid.pw_add] at eq
      have eq' : C=(U'++GapMid.pw Y j)++GapMid.pw Y N++
          (GapMid.pw Y (9-(j+N))++(V.drop (i%v)++W')) := by
        simpa only [C,Y,v,List.append_assoc] using eq
      have located := GapMid.seg_eq eq'
      simpa only [z,List.length_append,length_pw,ylen] using located
    have cell (j : ℕ) (room : j<9) : S71d.seg C (z j) (z (j+1))=Y := by
      have := lap j 1 (by omega)
      simpa only [GapMid.pw, List.replicate_one, List.flatten_cons,
        List.flatten_nil, List.append_nil, next] using this
    have blocks {W : Wd m} (side : SideBit T W) (embed : Y <:+: W) : False := by
      obtain ⟨a,ha,hit⟩ := pass.1
      rcases side with rfl | ⟨D,hD,hW⟩
      · have := embed.length_le; simp only [List.length_nil,ylen] at this; dsimp [v] at this;omega
      · exact side_noPow T hC hD hW ha (hit.trans embed)
    have mono {j l : ℕ} (h : j≤l) : z j≤z l :=
      Nat.add_le_add_left (Nat.mul_le_mul_right v h) _
    have z1 : s₀≤z 1 := by
      by_contra! back
      obtain ⟨d,hd,frac⟩ := leftFrac ((start.trans (mono (by decide : 0≤1))).trans_lt back)
      apply pass.2 d hd
      change FracPower d Y
      rw [← cell 0 (by decide)]
      exact S47.frac_sub frac (S71d.seg_sub C start back.le)
    have z2 : c≤z 2 := by
      by_contra! back
      apply blocks side0
      rw [← cell 1 (by decide),← first]
      exact S71d.seg_sub C z1 back.le
    have z8 : z 8≤s₃ := by
      by_contra! back
      obtain ⟨d,hd,frac⟩ := rightFrac (back.le.trans ((mono (by decide : 8≤9)).trans stop))
      apply pass.2 d hd
      change FracPower d Y
      rw [← cell 8 (by decide)]
      exact S47.frac_sub frac (S71d.seg_sub C back.le stop)
    have z7 : z 7≤b := by
      by_contra! back
      apply blocks side1
      rw [← cell 7 (by decide),← last]
      exact S71d.seg_sub C back.le z8
    have z6 : z 6≤s₁ := by
      by_contra! back
      have zlen : z 6+Y.length=z 7 := next 6
      have eq := align (z 6) Y.length (by omega) (by omega)
      have sp := cell 6 (by decide)
      rw [← zlen] at sp
      have sub := S71d.seg_sub (A'' ++ E ++ []) (i:=A''.length) (j:=A''.length+E.length)
        (i':=pp+(z 6-c)) (j':=pp+(z 6-c)+Y.length) (by omega) (by omega)
      rw [hE_seg,← eq,sp] at sub
      obtain ⟨d,hd,hit⟩ := pass.1
      exact E_noPow T hk (by omega) hC inst.1.2.2.2.2.1 hd (hit.trans sub)
    have within : z 2+(GapMid.pw Y 4).length≤s₁ := by
      have l := z6
      simp only [z,length_pw,ylen] at l ⊢
      omega
    obtain ⟨D,P,u,S,pz,pa,tr,before,-⟩ := landed (K:=GapMid.pw Y 4)
      (by rw [length_pw,ylen];dsimp [v];omega) z2 within (lap 2 4 (by decide))
    exact four_cells10 T hT hodd hn short pass pz.choose_spec.symm pa.choose_spec.symm
      scan inst.1.1 tr (by omega)
  · have same := tight_mm T tight data
    subst mm
    have tight' : ∀ d ∈ (ctxR T).Root, ∀ j : ℕ, ¬ GapMid.pw d 11 <:+: V.rotate j :=
      fun d hd j => tight d hd j
    have D := Loc4.patD_rotV T hC nr data
    by_cases anch : q0 T dec A'' E [] L ≤ c
    · obtain ⟨g, hg8, hgc, hgb⟩ := raw'
      have three : ∀ jj, jj + 3 ≤ 8 → c ≤ U.length + jj*V.length →
          U.length + (jj+2)*V.length + (w0 a₀ a₁ 10).length ≤ s₁ →
          U.length + (jj+3)*V.length + (w0 a₀ a₁ 10).length ≤ b → False := by
        intro jj jj8 hc0 h2 h3
        have e2 := zz jj 2
        have e3 := zz jj 3
        have lp2 := lenPat 2
        have lp3 := lenPat 3
        have pre8 := Nat.mul_le_mul_right V.length jj8
        have sp0 := spellAt jj 3 (by omega)
        have al := align (U.length + jj*V.length) (Pat (V.rotate kr) (w0 a₀ a₁ 10) 3).length hc0
          (by omega)
        rw [sp0] at al
        have lp2' : (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) 10 ++ a₀) 2).length =
            2 * V.length + (w0 a₀ a₁ 10).length := lenPat 2
        have lp3' : (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) 10 ++ a₀) 3).length =
            3 * V.length + (w0 a₀ a₁ 10).length := lenPat 3
        have wp : 0 < (w0 a₀ a₁ 10).length := wpos
        have ppL : pp < A''.length := by clear * - hc0 h2 hs1 hMc wp e2; omega
        have ppq : pp < qq := by clear * - hc0 h2 hs1 hMc wp e2; omega
        obtain ⟨P,u,S,E₂,tr,sideE,sideWord⟩ := stE.2 ppL ppq
        have zeq : A'' ++ E ++ [] = (P ++ u) ++ E₂ ++ (A'' ++ E ++ []).drop pp := by
          conv_lhs => rw [tr.1.1]
          rw [sideWord]
          simp only [List.append_assoc]
        have zl := congrArg List.length zeq
        have segE := GapMid.seg_eq zeq
        simp only [List.length_append, List.length_drop, List.length_nil] at zl segE
        have ppZ : pp ≤ A''.length + E.length := by clear * - hpq hqZ Zlen; omega
        have ppE : pp = P.length + u.length + E₂.length := by clear * - zl ppZ; omega
        have side : S47.Short (ctxR T) 10 (S71d.seg (A'' ++ E ++ []) (P.length+u.length) pp) := by
          rw [ppE, segE]
          exact S47.side_short hC sideE
        obtain ⟨l, hl⟩ : ∃ l, l = U.length + (jj+3)*V.length + (w0 a₀ a₁ 10).length - c := ⟨_, rfl⟩
        have cl : c + l ≤ b := by clear * - hl h3 hc0 e3; omega
        have al2 := align c l le_rfl cl
        simp only [Nat.sub_self, Nat.add_zero] at al2
        have clq : c + l ≤ q0 T dec A'' E [] L + 10*V.length := by
          clear * - hl op rm pre8 wle hc0 e3; omega
        have fV : FracPower V (S71d.seg (Cw T dec A'' E []) c (c + l)) := by
          have h1 := S71d.seg_sub (Cw T dec A'' E []) (i := q0 T dec A'' E [] L)
            (j := q0 T dec A'' E [] L + 10*V.length) (i' := c) (j' := c + l) anch clq
          rw [winSpell] at h1
          exact ⟨10, h1⟩
        have band := tight_band12 hC nr.1 vr tight' _ fV
        rw [al2] at band
        have g3 : pp + (U.length + jj*V.length - c) +
            (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) 10 ++ a₀) 2).length ≤ A''.length := by
          clear * - hc0 h2 hs1 hMc wp e2 lp2'; omega
        have g4 : pp + (U.length + jj*V.length - c) +
            (Pat (V.rotate kr) (GapMid.pw (a₀ ++ a₁) 10 ++ a₀) 3).length ≤ pp + l := by
          clear * - hl hc0 e3 lp3'; omega
        have g5 : pp + l ≤ (A'' ++ E ++ []).length := by
          clear * - cl hb hqZ hpq; omega
        exact WindowPrefix.oriented_three10 T hT hodd hn D (Z := A'' ++ E ++ []) (L := A'') (A := A)
          (raw := pp) (p := pp + (U.length + jj*V.length - c)) (far := pp + l)
          al.symm ((List.prefix_append _ _).trans (List.prefix_append _ _)) inst.1.2.2.1
          g3 (Nat.le_add_right _ _) g4 g5 scan inst.1.1 tr (by rw [ppE]; exact Nat.le_add_right _ _)
          side band
      by_cases fits : U.length + (j₁+2)*V.length + (w0 a₀ a₁ 10).length ≤ s₁
      · by_cases jg : j₁ ≤ g
        · apply three j₁ (by omega) hj₁c fits
          have := Nat.mul_le_mul_right V.length (show j₁+3 ≤ g+3 by omega)
          omega
        · apply three g (by omega) (by omega) ?_ (by omega)
          have := Nat.mul_le_mul_right V.length (show g+2 ≤ j₁+2 by omega)
          omega
      · have r := right (j₁+2) (by omega) (by omega)
        have j3 : j₁=3 := by omega
        obtain ⟨late,firstCore⟩ := hj₁bad j3
        obtain ⟨inside,lastCore⟩ := r.2.2 (by omega)
        exact Sp12D.twoEnd_contra T (by decide) hn nr data (N:=10) (by decide) winSpell hCq
          (by simp only [Nat.zero_mul,Nat.add_zero] at firstCore;omega) (by omega) (leftFrac late)
          (by omega) (rightFrac inside.le)
    · clear raw'
      have j0 : j₁=0 := hj₁clip (by omega)
      subst j₁
      have e4 := lenPat 4
      have e5 := lenPat 5
      have c0 : c ≤ U.length := by simpa using hj₁c
      by_cases six : U.length+5*V.length+(w0 a₀ a₁ 10).length≤s₁
      · obtain ⟨H,P,u,S,pz,pa,tr,before,-⟩ := landed (K:=Pat (V.rotate kr) (w0 a₀ a₁ 10) 5)
          (j:=U.length) (by omega) c0 (by omega) (by simpa using spellAt 0 5 (by decide))
        have fp : FracPower V (Pat (V.rotate kr) (w0 a₀ a₁ 10) 5) := by
          have inf := GapMid.pat_in_seg (C:=Cw T dec A'' E []) (j:=0) (w:=5) frame eqY
            (by decide) (s:=q0 T dec A'' E [] L) (s':=q0 T dec A'' E [] L+10*V.length)
            (by simp; omega) (by simp only [Nat.zero_mul,Nat.add_zero,yl];omega)
          rw [winSpell] at inf
          exact ⟨10,inf⟩
        exact six_marks10 T hT hodd hn D (short _ fp) pz pa scan inst.1.1 tr before
      · have r5 := right 5 (by decide) (not_le.mp six)
        obtain ⟨inside,lastCore⟩ := r5.2.2 (by decide)
        have fit4 : U.length+4*V.length+(w0 a₀ a₁ 10).length≤s₁ := by
          by_contra! bad
          have := right 4 (by decide) bad
          omega
        obtain ⟨H,P,u,S,pz,pa,tr,before,hH⟩ := landed (K:=Pat (V.rotate kr) (w0 a₀ a₁ 10) 4)
          (j:=U.length) (by omega) c0 (by omega) (by simpa using spellAt 0 4 (by decide))
        have fp : FracPower V (Pat (V.rotate kr) (w0 a₀ a₁ 10) 4) := by
          have inf := GapMid.pat_in_seg (C:=Cw T dec A'' E []) (j:=0) (w:=4) frame eqY
            (by decide) (s:=q0 T dec A'' E [] L) (s':=q0 T dec A'' E [] L+10*V.length)
            (by simp; omega) (by simp only [Nat.zero_mul,Nat.add_zero,yl];omega)
          rw [winSpell] at inf
          exact ⟨10,inf⟩
        have pzl := pz.length_le
        rw [List.length_append] at pzl
        refine five_marks10 T hT hodd hn D (short _ fp) pz pa scan inst.1.1 tr before ?_
        intro W hW b' v' occ early hi'
        have preW : H ++ Pat (V.rotate kr) (w0 a₀ a₁ 10) 4 <+: W := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hW
          rcases hW with rfl|rfl <;> assumption
        obtain ⟨r, req⟩ := preW
        have endb := Loc4.occ_leftK hC D (K:=4) (by decide) req.symm occ early
        rw [ctxR_τ, yl] at endb
        rw [yl] at hi'
        have hX : b' + v'.length ≤ (H ++ Pat (V.rotate kr) (w0 a₀ a₁ 10) 4).length := by
          rw [List.length_append]; omega
        have vZ : v' = S71b.win (A'' ++ E ++ []) b' v'.length := by
          have e1 := occ.win
          rw [win_pre ⟨r, req⟩ hX] at e1
          rw [win_pre pz hX, e1]
        obtain ⟨c', hc', fc', big⟩ := occ.root
        by_cases far : b' ≤ pp + (q0 T dec A'' E [] L - c)
        · obtain ⟨l', hl'⟩ : ∃ l', l' = U.length + V.length - q0 T dec A'' E [] L := ⟨_, rfl⟩
          have sub := win_sub (A'' ++ E ++ []) (i := b') (l := v'.length)
            (j := pp + (q0 T dec A'' E [] L - c)) (m := l') (by omega) (by omega) (by omega)
          rw [← vZ] at sub
          have al3 := align (q0 T dec A'' E [] L) l' (by omega) (by omega)
          have fl : ∃ d ∈ (ctxR T).Root, FracPower d
              (S71d.seg (Cw T dec A'' E []) (q0 T dec A'' E [] L) (q0 T dec A'' E [] L + l')) := by
            refine ⟨c', hc', ?_⟩
            rw [al3, L718.seg_eq_win, Nat.add_sub_cancel_left]
            exact S47.frac_sub fc' sub
          exact Sp12D.twoEnd_contra T (by decide) hn nr data (N:=10) (by decide) winSpell hCq
            (x := q0 T dec A'' E [] L + l') (y := s₃) (by omega) (by omega) fl
            (by omega) (rightFrac inside.le)
        · have al4 := align (c + (b' - pp)) v'.length (by omega) (by omega)
          rw [show pp + (c + (b' - pp) - c) = b' by omega] at al4
          have hv : v' = S71d.seg (Cw T dec A'' E []) (c + (b' - pp)) (c + (b' - pp) + v'.length) := by
            rw [al4, L718.seg_eq_win, Nat.add_sub_cancel_left]
            exact vZ
          have fV : FracPower V (S71d.seg (Cw T dec A'' E []) (c + (b' - pp))
              (c + (b' - pp) + v'.length)) := by
            have h1 := S71d.seg_sub (Cw T dec A'' E []) (i := q0 T dec A'' E [] L)
              (j := q0 T dec A'' E [] L + 10*V.length) (i' := c + (b' - pp))
              (j' := c + (b' - pp) + v'.length) (by omega) (by omega)
            rw [winSpell] at h1
            exact ⟨10, h1⟩
          exact (Nat.not_lt_of_le big) (short _ fV c' hc' v' (by rw [← hv]) fc')

theorem prefixExcluded10 {m n : ℕ} (odd : n%2=1) (floor : 377 ≤ n) :
    WindowBranches.PrefixExcluded m n := by
  intro k s w pref _
  rcases w with ⟨A,B,left,side,right,V,a₀,a₁,G,L,R,kr,mm,pre,choice⟩
  have hr := pref.1
  change right = [] at hr
  subst hr
  exact prefix_excluded10 s.val odd floor (by omega) s.property.1 pre choice

end BurnsideOdd.LayoutReduction
