import BurnsideOdd.Sp12YSigned
import BurnsideOdd.Rank2E

namespace BurnsideOdd.Sp12Y

open RankCtx RankR Low

variable {m n : ℕ}

theorem signed_turn (s : Final5.Stage3 m n 12 1) (odd : n%2=1) (hn : 449≤n)
    {a L u S v : Wd m} (ha : a∈(ctxR s.val).Root) (normal : NF n (L++u++S))
    (maximal : (ctxR s.val).MaxOcc L u S) (cv : (ctxR s.val).IsCompl a u v)
    (fits : u.length<n*a.length) (room : 12≤v.length) :
    ∃ (L₀ V S₀ : Wd m) (c c₁ d₁ d : Fin m × Bool) (e f h g : ℕ),
      L=L₀++List.replicate e c ∧ v=List.replicate f c₁++V++List.replicate h d₁ ∧
      S=List.replicate g d++S₀ ∧ 0<f ∧ 0<h ∧ f≤11 ∧ h≤11 ∧ f<a.length ∧ h<a.length ∧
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
  have left := signedJoin_eq s odd hn he' (by omega : 2*f<n) cr
  have right := signedJoin_eq s odd hn (by omega : 2*h<n) hg' dr
  have ax := (hyps T (by omega) (by decide) (by omega)).1
  have hb := ax.root_inv a ha
  rw [ctxR_winv] at hb
  have fp : FracPower (FreeGroup.invRev a) v := by
    have r := cv.append_winv
    rw [ctxR_winv,ctxR_n,ctxR_winv] at r
    exact ⟨n,(show v <+: (List.replicate n (FreeGroup.invRev a)).flatten from ⟨_,r⟩).isInfix⟩
  have lf := (line_run_lengths s hn hb fp (show List.replicate f c₁ <:+: v by
    rw [hvform,List.append_assoc];exact List.infix_append_left)).2
  have rf := (line_run_lengths s hn hb fp (show List.replicate h d₁ <:+: v by
    rw [hvform];exact List.infix_append_right)).2
  rw [FreeGroup.invRev_length] at lf rf
  have app := replace L₀ S₀ (by rw [← hL];exact normal.infix (by rw [List.append_assoc];exact List.infix_append_left)) hP₀
    (by rw [← hS];exact normal.infix List.infix_append_right) hS₀
  rw [← hL,← hS,left,right] at app
  refine ⟨L₀,V,S₀,c,c₁,d₁,d,e,f,h,g,hL,hvform,hS,hf,hh,by omega,by omega,lf,rf,app,?_⟩
  intro P Q hp hp' hq hq'
  simpa only [left,right] using replace P Q hp hp' hq hq'

end BurnsideOdd.Sp12Y
