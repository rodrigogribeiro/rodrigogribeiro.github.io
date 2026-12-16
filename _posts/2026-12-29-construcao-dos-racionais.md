---
layout: post
lang: pt-BR
alt_url: /blog/2026/constructing-the-rationals/
permalink: /pt/blog/2026/construcao-dos-racionais/
title: "Construindo os conjuntos numéricos em Agda, parte 2: os racionais"
description: "Os números racionais como frações de inteiros: operações de corpo bem definidas, o inverso, a ordem, a densidade, a propriedade arquimediana e a enumerabilidade, e o que um assistente de provas ensina sobre como representá-los."
date: 2026-12-29
tags: [Agda, formalização, conjuntos numéricos, racionais]
render_with_liquid: false
related_posts: false
toc:
  sidebar: left
---

<style>
  /* Rouge has no Agda lexer; the Haskell one is close, but flags Unicode as errors. */
  .language-haskell .err { color: inherit; background: none; border: 0; }
</style>

Este é o segundo post da série sobre a construção dos conjuntos numéricos em Agda, seguindo o
livro _A Construção dos Números_, de Jamil Ferreira. O
[primeiro post](/pt/blog/2026/construcao-dos-inteiros/) construiu os inteiros a partir de pares
de números naturais; agora construímos os **números racionais** a partir de pares de inteiros. O padrão é o mesmo (representantes, uma relação de equivalência, operações que precisam ser mostradas bem definidas), mas o resultado é mais rico: um **corpo**, com uma ordem densa e
arquimediana.

Como antes, todo o código abaixo foi copiado literalmente da formalização (Agda 2.7.0.1,
biblioteca padrão 2.2), disponível, com um `flake.nix`, na pasta
[`assets/code/number-constructions`](https://github.com/rodrigogribeiro/rodrigogribeiro.github.io/tree/master/assets/code/number-constructions)
do repositório deste site.

## Frações e sua igualdade

Em ℤ, a equação $$b \cdot x = a$$ só tem solução quando $$b$$ divide $$a$$. Acrescentamos as
soluções que faltam representando o quociente $$a / b$$ pelo par $$(a, b)$$, com $$b \neq 0$$.
Duas frações representam o mesmo racional quando são proporcionais:

$$
\frac{a}{b} \sim \frac{c}{d} \iff a \cdot d = c \cdot b .
$$

Toda classe contém uma fração com denominador **positivo** (basta multiplicar numerador e
denominador por $$-1$$, se necessário). A formalização guarda os racionais nessa forma, o que
simplifica muito a ordem, e oferece o construtor geral `fraction` para qualquer denominador não
nulo. Um racional é um registro com numerador, denominador e uma prova de que o denominador é
positivo:

```haskell
-- The positivity proof is *irrelevant*: two fractions with the same
-- numerator and denominator are the same, whatever proof was used.  This
-- keeps the type checker from comparing (large) proof terms.
record ℚ : Set where
  constructor frac
  field
    num      : ℤ
    den      : ℤ
    .den-pos : Pos den
open ℚ public

-- The positivity of the denominator, recovered in relevant form
-- (positivity of an integer is decidable).
den>0 : ∀ q → Pos (den q)
den>0 (frac n d d>0) = recompute (0ℤ Z.<? d) d>0
```

e a igualdade de racionais é a relação acima:

```haskell
-- a/b ~ c/d  ⇔  a·d = c·b
infix 4 _≈_
record _≈_ (p q : ℚ) : Set where
  constructor ≈ᵠ
  field
    unwrap : num p *ℤ den q ≈ℤ num q *ℤ den p
open _≈_ public
```

Dois detalhes merecem explicação.

O ponto em `.den-pos` torna a prova de positividade **irrelevante**: o Agda considera iguais
quaisquer duas provas de `Pos den` e nunca olha dentro delas. Não é uma escolha cosmética. Sem
isso, sempre que o verificador compara dois racionais, compara também as provas de
positividade (termos grandes construídos a partir dos lemas de ordem de ℤ), e uma prova sobre
o inverso levava quase quatro minutos para ser verificada. Com o campo irrelevante, leva
milissegundos. Quando de fato precisamos da prova numa computação (por exemplo, para cancelar um
denominador positivo), `den>0` a reconstrói com `recompute`, o que é possível porque a
positividade de um inteiro é decidível.

O segundo detalhe é, de novo, o uso de um registro para a equivalência, `≈ᵠ`, para que o Agda
possa inferir os racionais envolvidos a partir do tipo de uma prova.

A transitividade é onde os denominadores positivos compensam: de $$ad = cb$$ e $$cf = ed$$
obtemos $$(af)d = (eb)d$$ e, como $$d > 0$$, ele pode ser cancelado:

```haskell
≈-trans : ∀ {p q r} → p ≈ q → q ≈ r → p ≈ r
≈-trans {frac a b _} {y@(frac c d _)} {frac e f _} (≈ᵠ p) (≈ᵠ q) =
  ≈ᵠ (Z.*-cancelʳ-≈-pos (den>0 y) (begin
    (a *ℤ f) *ℤ d     ≈⟨ solve #3 (λ a f d → (a :* f) :* d := (a :* d) :* f) Z.≈-refl a f d ⟩
    (a *ℤ d) *ℤ f     ≈⟨ Z.*-cong p (Z.≈-refl {f}) ⟩
    (c *ℤ b) *ℤ f     ≈⟨ solve #3 (λ c b f → (c :* b) :* f := (c :* f) :* b) Z.≈-refl c b f ⟩
    (c *ℤ f) *ℤ b     ≈⟨ Z.*-cong q (Z.≈-refl {b}) ⟩
    (e *ℤ d) *ℤ b     ≈⟨ solve #3 (λ e d b → (e :* d) :* b := (e :* b) :* d) Z.≈-refl e d b ⟩
    (e *ℤ b) *ℤ d     ∎))
  where open ZR
```

## Operações

As operações são as conhecidas; o denominador de uma soma ou de um produto é o produto dos
denominadores, que é positivo:

```haskell
-- a/b + c/d = (a·d + c·b)/(b·d)
_+_ : ℚ → ℚ → ℚ
frac a b b>0 + frac c d d>0 = frac (a *ℤ d +ℤ c *ℤ b) (b *ℤ d) (Z.pos*pos b>0 d>0)

-_ : ℚ → ℚ
- frac a b b>0 = frac (-ℤ a) b b>0

_-_ : ℚ → ℚ → ℚ
p - q = p + (- q)

-- a/b · c/d = (a·c)/(b·d)
_*_ : ℚ → ℚ → ℚ
frac a b b>0 * frac c d d>0 = frac (a *ℤ c) (b *ℤ d) (Z.pos*pos b>0 d>0)
```

A boa definição e todas as leis de corpo são identidades entre inteiros e, por isso, são provadas
pelo resolvedor de anéis para ℤ construído no post anterior. Por exemplo, a associatividade da
adição é uma identidade polinomial em seis variáveis inteiras:

```haskell
+-assoc : ∀ p q r → (p + q) + r ≈ p + (q + r)
+-assoc (frac a b _) (frac c d _) (frac e f _) = ≈ᵠ (solve #6
  (λ a b c d e f → ((a :* d :+ c :* b) :* f :+ e :* (b :* d)) :* (b :* (d :* f))
                 := (a :* (d :* f) :+ (c :* f :+ e :* d) :* b) :* ((b :* d) :* f))
  Z.≈-refl a b c d e f)
```

## O inverso

O inverso de $$a/b$$, para $$a \neq 0$$, é $$b/a$$, mas, para manter o denominador positivo,
precisamos olhar o sinal de $$a$$: se $$a < 0$$, o inverso é $$(-b)/(-a)$$. O resultado da
comparação é passado como argumento para uma função auxiliar, assim como a prova de que
$$a \neq 0$$:

```haskell
inverse : (a b : ℤ) → .(Pos b) → Z.Tri a 0ℤ → ¬ (a ≈ℤ 0ℤ) → ℚ
inverse a b b>0 (Z.tri< a<0) _   = frac (-ℤ b) (-ℤ a) (Z.<-resp-≈ Z.-0≈0 Z.≈-refl (Z.neg-anti-< a<0))
inverse a b b>0 (Z.tri≈ a≈0) a≉0 = ⊥-elim (a≉0 a≈0)
inverse a b b>0 (Z.tri> 0<a) _   = frac b a 0<a
```

```haskell
_⁻¹ : (p : ℚ) → {¬ (p ≈ 0ℚ)} → ℚ
_⁻¹ (frac a b b>0) {p≉0} = inverse a b b>0 (Z.compare a 0ℤ) (λ a≈0 → p≉0 (num≈0⇒≈0 a≈0))
```

A estrutura dessas poucas linhas é resultado de várias lições sobre _como_ um assistente de
provas verifica provas. Uma prova ingênua de $$p \cdot p^{-1} \approx 1$$ por análise de casos
sobre o sinal do numerador fez o Agda avaliar simbolicamente a comparação de duas _variáveis_,
repetidas vezes, até esgotar a memória (estava usando 29 GB quando o sistema operacional o
encerrou). A correção é um princípio geral que aparece em todo o desenvolvimento: **nunca analise
uma expressão complicada; prove o resultado para uma variável e instancie depois**. Aqui, a prova
de correção (`inverse-correct`) é por análise de casos sobre o resultado da comparação `t`, que é
uma variável; a definição de `_⁻¹` apenas fornece `Z.compare a 0ℤ`.

## A ordem

Com denominadores positivos, a ordem é definida pela multiplicação cruzada:

```haskell
record _≤_ (p q : ℚ) : Set where
  constructor ≤ᵠ
  field
    unwrap≤ : num p *ℤ den q ≤ℤ num q *ℤ den p
```

Como toda relação sobre um quociente, precisamos verificar que ela não depende dos
representantes. A prova multiplica a hipótese pelo produto (positivo) dos outros denominadores e
cancela:

```haskell
≤-resp-≈ : ∀ {p p′ q q′} → p ≈ p′ → q ≈ q′ → p ≤ q → p′ ≤ q′
≤-resp-≈ {p@(frac a b _)} {p′@(frac a′ b′ _)} {q@(frac c d _)} {q′@(frac c′ d′ _)} (≈ᵠ e₁) (≈ᵠ e₂) (≤ᵠ le) =
  ≤ᵠ (Z.*-cancelʳ-≤-pos (dd>0 p q) (Z.≤-resp-≈ l r (Z.*-monoʳ-≤-nonneg (pos⇒nonneg (dd>0 p′ q′)) le)))
  where
    open ZR
    l : (a *ℤ d) *ℤ (b′ *ℤ d′) ≈ℤ (a′ *ℤ d′) *ℤ (b *ℤ d)
    l = begin
      (a *ℤ d) *ℤ (b′ *ℤ d′)   ≈⟨ solve #4 (λ a d b′ d′ → (a :* d) :* (b′ :* d′) := (a :* b′) :* (d :* d′)) Z.≈-refl a d b′ d′ ⟩
      (a *ℤ b′) *ℤ (d *ℤ d′)   ≈⟨ Z.*-cong e₁ (Z.≈-refl {d *ℤ d′}) ⟩
      (a′ *ℤ b) *ℤ (d *ℤ d′)   ≈⟨ solve #4 (λ a′ b d d′ → (a′ :* b) :* (d :* d′) := (a′ :* d′) :* (b :* d)) Z.≈-refl a′ b d d′ ⟩
      (a′ *ℤ d′) *ℤ (b *ℤ d)   ∎
    r : (c *ℤ b) *ℤ (b′ *ℤ d′) ≈ℤ (c′ *ℤ b′) *ℤ (b *ℤ d)
    r = begin
      (c *ℤ b) *ℤ (b′ *ℤ d′)   ≈⟨ solve #4 (λ c b b′ d′ → (c :* b) :* (b′ :* d′) := (c :* d′) :* (b :* b′)) Z.≈-refl c b b′ d′ ⟩
      (c *ℤ d′) *ℤ (b *ℤ b′)   ≈⟨ Z.*-cong e₂ (Z.≈-refl {b *ℤ b′}) ⟩
      (c′ *ℤ d) *ℤ (b *ℤ b′)   ≈⟨ solve #4 (λ c′ d b b′ → (c′ :* d) :* (b :* b′) := (c′ :* b′) :* (b :* d)) Z.≈-refl c′ d b b′ ⟩
      (c′ *ℤ b′) *ℤ (b *ℤ d)   ∎
```

O capítulo prova então que a ordem é total e decidível, que é compatível com a adição e com a
multiplicação por racionais não negativos, e as propriedades que distinguem ℚ de ℤ.

**Densidade.** Entre dois racionais quaisquer há outro, a média deles:

```haskell
mid : ℚ → ℚ → ℚ
mid p q = half (p + q)

density : ∀ {p q} → p < q → p < mid p q × mid p q < q
density {p} {q} p<q =
  <-resp-≈ (half-double p) ≈-refl (half-mono-< (+-monoʳ-< p p<q)) ,
  <-resp-≈ ≈-refl (half-double q) (half-mono-< (+-monoˡ-< q p<q))
```

**A propriedade arquimediana.** Todo racional é menor que algum número natural e, de forma mais
útil, para todo $$\varepsilon > 0$$ todo racional é menor que algum múltiplo
$$n \cdot \varepsilon$$: por menor que seja $$\varepsilon$$, cópias suficientes dele superam
qualquer número dado:

```haskell
archimedean : ∀ q → ∃[ n ] (q < ↑ (⁺ n))
archimedean q@(frac a b _) = suc Z.∣ a ∣ , <ᵠ (Z.≤-<-trans
  (Z.≤-trans (Z.≤-reflexive (Z.*-identityʳ a)) (Z.x≤⁺∣x∣ a))
```

```haskell
archimedean-ε : ∀ {ε} → 0ℚ < ε → ∀ q → ∃[ n ] (q < ↑ (⁺ n) * ε)
```

As duas propriedades são essenciais no próximo post: a densidade dá "espaço" dentro dos cortes
de Dedekind, e a propriedade arquimediana é o que faz o inverso aditivo de um número real
funcionar.

## ℚ é enumerável

Embora os racionais sejam densos (há infinitos deles entre quaisquer dois), eles ainda são
enumeráveis. A lista do post anterior, que enumera os pares de números naturais ao longo das
diagonais, combinada com a enumeração de ℤ, lista toda fração $$i/(j + 1)$$:

```haskell
ℚ-countable : Z.Countable ℚ-setoid
ℚ-countable = record { list = list ; complete = complete }
  where
    open Z.Enumerable Z.ℤ-enumerable using (to; from; to∘from)
    entry : ℕ × ℕ → ℚ
    entry (i , j) = to i /suc j
    list : ℕ → ℚ
    list n = entry (Z.unpair n)
    complete : ∀ q → ∃[ n ] (list n ≈ q)
    complete q@(frac a b _) with Z.pos⇒∃ (den>0 q)
    ... | k , b≈ with Z.Countable.complete Z.ℕ×ℕ-countable (from a , k)
    ...   | n , e = n , ≡.subst (λ t → entry t ≈ q) (≡.sym e)
                          (≈ᵠ (Z.*-cong (to∘from a) b≈))
```

## ℚ como corpo ordenado

A seção 4.4 do livro reúne essas propriedades numa única noção: um **corpo ordenado** é um corpo
com uma ordem total compatível com a adição e tal que o produto de elementos não negativos é não
negativo. A formalização a enuncia uma única vez, para qualquer conjunto com uma relação de
equivalência, para que possa ser reutilizada:

```haskell
-- The carrier may live in any universe (ℝ, a type of predicates on ℚ,
-- lives in Set₁); the relations are always propositions in Set.
record IsOrderedField {a : Level} {A : Set a} (_≈′_ _≤′_ : A → A → Set)
                      (_+′_ _*′_ : A → A → A) (-′_ : A → A) (0# 1# : A) : Set a where
  field
    isEquivalence : IsEquivalence _≈′_
    +-congᶠ     : ∀ {x x′ y y′} → x ≈′ x′ → y ≈′ y′ → (x +′ y) ≈′ (x′ +′ y′)
    *-congᶠ     : ∀ {x x′ y y′} → x ≈′ x′ → y ≈′ y′ → (x *′ y) ≈′ (x′ *′ y′)
    -‿congᶠ     : ∀ {x y} → x ≈′ y → (-′ x) ≈′ (-′ y)
    +-assocᶠ    : ∀ x y z → ((x +′ y) +′ z) ≈′ (x +′ (y +′ z))
    +-commᶠ     : ∀ x y → (x +′ y) ≈′ (y +′ x)
    +-identityˡᶠ : ∀ x → (0# +′ x) ≈′ x
    +-inverseˡᶠ : ∀ x → ((-′ x) +′ x) ≈′ 0#
    *-assocᶠ    : ∀ x y z → ((x *′ y) *′ z) ≈′ (x *′ (y *′ z))
    *-commᶠ     : ∀ x y → (x *′ y) ≈′ (y *′ x)
    *-identityˡᶠ : ∀ x → (1# *′ x) ≈′ x
    distribˡᶠ   : ∀ x y z → (x *′ (y +′ z)) ≈′ ((x *′ y) +′ (x *′ z))
    0≉1ᶠ        : ¬ (0# ≈′ 1#)
    *-inverseᶠ  : ∀ x → ¬ (x ≈′ 0#) → ∃[ y ] ((x *′ y) ≈′ 1#)
    ≤-resp-≈ᶠ   : ∀ {x x′ y y′} → x ≈′ x′ → y ≈′ y′ → x ≤′ y → x′ ≤′ y′
    ≤-reflᶠ     : ∀ {x} → x ≤′ x
    ≤-transᶠ    : ∀ {x y z} → x ≤′ y → y ≤′ z → x ≤′ z
    ≤-antisymᶠ  : ∀ {x y} → x ≤′ y → y ≤′ x → x ≈′ y
    ≤-totalᶠ    : ∀ x y → (x ≤′ y) ⊎ (y ≤′ x)
    +-mono-≤ᶠ   : ∀ {x y} z → x ≤′ y → (x +′ z) ≤′ (y +′ z)
    *-nonnegᶠ   : ∀ {x y} → 0# ≤′ x → 0# ≤′ y → 0# ≤′ (x *′ y)
```

Todo corpo ordenado satisfaz, por exemplo, $$0 \le x \cdot x$$ e, portanto, $$-1$$ nunca é não
negativo:

```haskell
0≤x*x : ∀ x → 0# ≤′ (x *′ x)
0≤x*x x with ≤-totalᶠ 0# x
... | inj₁ 0≤x = *-nonnegᶠ 0≤x 0≤x
... | inj₂ x≤0 = ≤-resp-≈ᶠ refl~ square (*-nonnegᶠ 0≤-x 0≤-x)
  where
    0≤-x = nonpos⇒neg-nonneg x≤0
    -- (−x)(−x) = −(x·(−x)) = −(−(x·x)) = x·x
    square : ((-′ x) *′ (-′ x)) ≈′ (x *′ x)
    square = trans~ (sym~ (-‿distribˡ-* x (-′ x)))
             (trans~ (-‿congᶠ (sym~ (-‿distribʳ-* x x))) (-‿involutive (x *′ x)))
```

Esse pequeno lema reaparece no último capítulo do livro: como $$i^2 = -1$$, nenhuma ordem pode
fazer dos números complexos um corpo ordenado. E ℚ é uma instância:

```haskell
ℚ-isOrderedField : IsOrderedField _≈_ _≤_ _+_ _*_ -_ 0ℚ 1ℚ
ℚ-isOrderedField = record
  { isEquivalence = ≈-isEquivalence
  ; +-congᶠ = +-cong ; *-congᶠ = *-cong ; -‿congᶠ = -‿cong
  ; +-assocᶠ = +-assoc ; +-commᶠ = +-comm ; +-identityˡᶠ = +-identityˡ ; +-inverseˡᶠ = +-inverseˡ
  ; *-assocᶠ = *-assoc ; *-commᶠ = *-comm ; *-identityˡᶠ = *-identityˡ ; distribˡᶠ = *-distribˡ-+
  ; 0≉1ᶠ = 0≉1
  ; *-inverseᶠ = λ x x≉0 → _⁻¹ x {x≉0} , *-inverseʳ x {x≉0}
  ; ≤-resp-≈ᶠ = ≤-resp-≈ ; ≤-reflᶠ = ≤-refl ; ≤-transᶠ = ≤-trans ; ≤-antisymᶠ = ≤-antisym
  ; ≤-totalᶠ = ≤-total ; +-mono-≤ᶠ = λ z x≤y → +-monoˡ-≤ z x≤y ; *-nonnegᶠ = nonneg*nonneg }
```

## O que falta a ℚ

Os racionais têm tudo o que um algebrista poderia querer, mas têm **buracos**: a equação
$$x^2 = 2$$ não tem solução racional, e o conjunto dos racionais cujo quadrado é menor que 2 não
tem menor limitante superior em ℚ. Preencher esses buracos é o assunto do próximo post, em que os
números reais são construídos como **cortes de Dedekind** de racionais, e em que, pela primeira
vez na série, precisaremos da lógica clássica.

## Referências

- J. Ferreira. _A Construção dos Números_. Textos Universitários, SBM.
- E. Landau. _Foundations of Analysis_. Chelsea, 1951.
- The Agda Team. _Agda documentation: irrelevance and opaque definitions_.
