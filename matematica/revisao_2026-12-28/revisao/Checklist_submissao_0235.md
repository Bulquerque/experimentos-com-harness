# Auditoria de correspondência e prioridade — 28/12/2026 (02h30 BRT)
Complemento dos sete certificados recompilados. Não é nova prova nem declaração de primazia.

## 1. London — prioridade alta
Original: https://arxiv.org/html/2605.26695v1#S2 e https://arxiv.org/html/2605.26695v1#S7
- Definição 2.1: o jogo mantém os vértices, substitui o emparelhamento pelas incidências ao novo vértice, e particiona todas as arestas. Em Game.lean, Matching, grow, Cut, side e Can traduzem essas operações, inclusive a escolha adversarial de qualquer bit. Emb é injetiva e preserva arestas, sem impor subgrafo induzido. A semente Fin 2 × Fin N é finita e livre de triângulos.
- Definições 4.3 e 7.3: TwoSupported em Main.lean exige dois conjuntos de k vértices, cada um completo, parceiros externos distintos de TODOS os vértices de ambos os núcleos; Matching tem apenas as arestas especificadas. Isso implica a compatibilidade exigida. O certificado é até mais forte que a hipótese condicional da conjectura 7.5: fornece uma semente diretamente para cada k≥3.
- O manuscrito explica o emparelhamento por rotação e o corte em metades, que não precisa separar os vértices acumulados. Este é o ponto mais importante para um revisor conferir.
- k=5, N=2048 por parte e 11 rodadas: limite superior; abertura do paper sobre tempo mínimo não resolvida. Não sugerir solução para sementes de cintura arbitrária.
- Busca por título e arXiv não identificou resolução concorrente nas páginas consultadas; revisão humana e nova busca de citações são necessárias antes da submissão.

## 2. Supertokens — prioridade média/alta, escopo específico
Original: https://arxiv.org/html/2611.06275v1#S4.SS4
Core.lean contém quatro coordenadas inteiras e quatro proibições de igualdades triplas; nos quatro rótulos isso equivale a capacidade ≤2. InBounds vai de 0 a 2m, adjacência inclui a aresta de fechamento. Step muda apenas um rótulo; Walk conta passos. Diameter.lean prova o limite global mínimo 4m+1 para todos m≥1. O recorte k=4,s=2 satisfaz k≤2ms para m≥1, portanto coincide com o ramo inferior da conjectura. Não é a conjectura geral.
Trabalho contemporâneo relevante, a citar:
- https://rainwangphy.github.io/aftd-platform/blog/2026-12-02-op-1169-2/ reduz problemas de alta densidade a casos de fronteira e cobre um conjunto especial de pares. Também resume o limite de pares antipodais em capacidade dois.
- https://rainwangphy.github.io/aftd-platform/blog/2026-12-02-op-1169-3/ resolve recorte de C5 em capacidades pares próximas da saturação; nele k=10t−h≥9t, não k=4.
- https://rainwangphy.github.io/aftd-platform/blog/2026-12-22-op-1169/ trata rotas assinadas em uma região enraizada, especialmente visando uma vaga. Não declara a igualdade para todos os pares com quatro fichas.
- https://rainwangphy.github.io/aftd-platform/d/supertoken_cycle_two_ended_escape_counterexample/ demonstra uma obstrução para C7/k4/s2, não determina o diâmetro; a distância do par é 7, compatível com nosso diâmetro 13.
O resultado de primeira faixa 2s≤k≤3s−3 exige s≥3 para intervalo não vazio, não contém s=2. Não alegar que ninguém trabalhou no problema; o caso C3 e os valores finitos tabulados pelos autores precedem este trabalho.

## 3. Riis — prioridade média
https://arxiv.org/html/2612.33153v1#S2
FiveAtMost exige cinco palavras não vazias de comprimento ≤11, perfis distintos e vitória estrita cíclica. Os comprimentos são 11,7,9,10,10; portanto não é a questão de palavras com o mesmo comprimento. A igualdade do ótimo precisa do limite inferior publicado de Riis; este Lean verifica a construção do limite superior. Exigir que o leitor confira as convenções de lançamento, empate e reinício em Score/Model/History antes de afirmar equivalência completa. Não atribuir ao certificado o limite inferior externo.

## 4. Packing — prioridade alta
https://arxiv.org/html/2603.25113v1#S5
Graph.lean define Packing (cores 1 a 4; para vértices distintos da mesma cor i, todas as caminhadas têm comprimento >i). Structure.lean define ZeroSat pela ausência de arestas entre dois ramos de grau 3 sob hipótese Subcubic; ShortAtBranches exige triângulo ou quadrado com vértices distintos. Final.lean prova conjecture_1 para todo Fin N e optimality com testemunha de seis vértices. Literal.lean converte para quatro cores com índice 0..3 e restrição de distância i+1. A hipótese local não é uma condição global de cintura. O grafo desconexo também é admitido.

## 5. Wagner — prioridade baixa como pesquisa original, alta como exemplo explicável
https://ajc.maths.uq.edu.au/pdf/95/ajc_v95_p459.pdf
Wagner.negative_answer é exatamente uma negação universal para cinco cores com distâncias (1,2,2,2,2) e a hipótese local. Não refuta Conjectura 1 em 2603.25113, que exige saturação zero. A propriedade do grafo não é novidade absoluta: Gastineau e Togni, https://arxiv.org/abs/1403.7495, artigo de 2016, tabela de grafos cúbicos. Citar anterioridade. A classificação de dois grafos mínimos é de censo/prova textual, não parte da declaração negativa Lean. O link AJC foi anteriormente verificado no pacote; esta consulta não conseguiu recuperar a página. Conferir novamente antes de enviar.

## 6. Bicirculantes — contribuição especializada, não solução geral de Rozman
https://arxiv.org/html/2612.00348v1#S5.SS3
PaperOrbit.lean exige primo p, dimensão p^(e+1)≥3, simplicidade, conexidade, grau quatro e duas órbitas iguais. Conclui equivalência distance-magic com W(p^(e+1)) e rotulação autoinversa nos positivos. Não cobre a família (iii) geral (tamanho de órbita 12m não é potência de primo). O título deve declarar a restrição; evitar apresentar como resolução da questão original.

## 7. Miyadera — recorte do problema
https://arxiv.org/html/2612.00079v1#S8
TeacherFinal.lean prova que o denominador dos gabaritos legais é positivo e que a soma literal de acertos possui ótimo único em best n, para n ímpar≥9. Main.lean bestBit usa índice de base zero i=2 ou i+3=n; significa F na terceira e antepenúltima posições, V nas outras. A uniformidade decorre do peso fixado w(d)=1[d=1]; o resultado não abrange outros pesos e o padrão já era sugerido empiricamente no artigo. O gabarito e a estratégia de resposta não têm necessariamente a mesma restrição; não confundi-los.

## Antes de qualquer submissão
1. Ler pessoalmente os enunciados e provas; conferir definições entre manuscrito, fonte e código.
2. Usar exatamente a versão 4.12.0 do Lean, registrar hashes do repositório e dependências; anexar log das sete compilações e declaração de axiomas. Não dizer que Lean garante prioridade bibliográfica.
3. Atualizar consulta de arXiv, MathSciNet/zbMATH (se houver acesso), citações e páginas dos autores; pedir parecer de um matemático. Busca aberta não permite assegurar ausência de anterioridade.
4. Declarar uso substancial de IA na descoberta, escrita e formalização; humano assume responsabilidade pelo texto e conteúdo após revisão.
5. Separar os Sete resultados (três deles com escopo de recorte, e um exemplo já conhecido). Melhor começar pelos manuscritos London e Packing; Riis, Supertokens e Miyadera como notas específicas. Wagner e Rose exigem especial cuidado na formulação de novidade.
6. Nenhum envio a autor, revista ou arXiv foi feito nesta rodada.
