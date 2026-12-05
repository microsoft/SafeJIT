(function () {
  'use strict';
  var root = document.body.dataset.root || '';

  // the sticky header's height, for scroll-padding-top (it wraps on narrow windows)
  var hdr = document.querySelector('header');
  function fitHeader() {
    document.documentElement.style.setProperty('--hdr', hdr.offsetHeight + 'px');
  }
  if (hdr) {
    fitHeader();
    window.addEventListener('resize', fitHeader);
    if (location.hash) {  // the initial jump happened before the padding was known
      var t = document.getElementById(decodeURIComponent(location.hash.slice(1)));
      if (t) t.scrollIntoView();
    }
  }

  // Lean files: a click on a line number links to the line
  document.querySelectorAll('.lines').forEach(function (ls) {
    ls.addEventListener('click', function (e) {
      var d = e.target;
      if (d.parentNode !== ls || !d.id) return;
      var pad = parseFloat(getComputedStyle(d).paddingLeft);
      if (e.clientX - d.getBoundingClientRect().left < pad) location.hash = d.id;
    });
  });

  // search box
  var q = document.getElementById('q'), qr = document.getElementById('qr'), sel = -1;
  function show() {
    var s = q.value.trim().toLowerCase();
    qr.innerHTML = '';
    sel = -1;
    if (!s || !window.SEARCH) { qr.classList.remove('on'); return; }
    var hits = [];
    for (var i = 0; i < SEARCH.length && hits.length < 400; i++) {
      var n = SEARCH[i][0].toLowerCase(), k = n.indexOf(s);
      if (k >= 0) hits.push([k === 0 ? (n === s ? 0 : 1) : 2, n.length, SEARCH[i]]);
    }
    hits.sort(function (a, b) { return a[0] - b[0] || a[1] - b[1]; });
    hits.slice(0, 60).forEach(function (h) {
      var li = document.createElement('li'), a = document.createElement('a'), t = document.createElement('span');
      a.href = root + h[2][2];
      a.textContent = h[2][0];
      t.textContent = h[2][1];
      a.appendChild(t);
      li.appendChild(a);
      qr.appendChild(li);
    });
    qr.classList.toggle('on', hits.length > 0);
  }
  if (q) {
    q.addEventListener('input', show);
    q.addEventListener('keydown', function (e) {
      var items = qr.querySelectorAll('li');
      if (e.key === 'ArrowDown' || e.key === 'ArrowUp') {
        e.preventDefault();
        if (items[sel]) items[sel].classList.remove('sel');
        sel = Math.max(0, Math.min(items.length - 1, sel + (e.key === 'ArrowDown' ? 1 : -1)));
        if (items[sel]) { items[sel].classList.add('sel'); items[sel].scrollIntoView({block: 'nearest'}); }
      } else if (e.key === 'Enter') {
        var it = items[sel >= 0 ? sel : 0];
        if (it) location.href = it.firstChild.href;
      } else if (e.key === 'Escape') {
        qr.classList.remove('on');
      }
    });
    document.addEventListener('click', function (e) {
      if (!q.parentNode.contains(e.target)) qr.classList.remove('on');
    });
    document.addEventListener('keydown', function (e) {
      if (e.key === '/' && document.activeElement !== q) { e.preventDefault(); q.focus(); }
    });
  }

  // assembly toggles
  document.querySelectorAll('input[data-hide]').forEach(function (cb) {
    function upd() { document.body.classList.toggle(cb.dataset.hide, !cb.checked); }
    cb.addEventListener('change', upd);
    upd();
  });

  // C lines compiled into several functions: list them all
  var tbl = document.querySelector('table.src.c'), pop = null;
  if (tbl) {
    var locs = JSON.parse(tbl.dataset.locs || '{}');
    tbl.addEventListener('click', function (e) {
      var b = e.target.closest('a.b[data-l]');
      if (!b) return;
      var l = locs[b.dataset.l] && locs[b.dataset.l][b.dataset.a];
      if (!l || l.length < 2 || e.ctrlKey || e.metaKey) return;
      e.preventDefault();
      if (pop) pop.remove();
      pop = document.createElement('div');
      pop.id = 'pop';
      l.forEach(function (x) {
        var a = document.createElement('a');
        a.href = root + 'asm/' + b.dataset.a + '/' + x[0] + '.html#a' + x[1];
        a.textContent = x[0] + ' @ ' + x[1];
        pop.appendChild(a);
      });
      var r = b.getBoundingClientRect();
      pop.style.left = (r.left + window.scrollX) + 'px';
      pop.style.top = (r.bottom + window.scrollY + 2) + 'px';
      document.body.appendChild(pop);
      e.stopPropagation();
    });
    document.addEventListener('click', function (e) {
      if (pop && !pop.contains(e.target)) { pop.remove(); pop = null; }
    });
  }
})();
